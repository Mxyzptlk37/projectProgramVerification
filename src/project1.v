From pv Require Import library.

(*
  Student 1: Bas Schram (s1077289)
  Student 2: Merijn Spitters (S1075318)
*)

(* ########################################################################## *)
(** * Introduction *)
(* ########################################################################## *)

(** Deliverables: You should hand in a single Rocq file with your solution. The
project consists of a basic part and several extensions. You have to pick
**at least** one extension. You are advised to first complete the basic part
of the project before starting to work on an extension. *)

(** The grade of the project is based on the following criteria:

1. Difficulty: Depending on the difficulty of the extension, you can get a
   higher grade. You are also allowed to do multiple extensions if you want a
   very high grade. (Note that doing multiple extensions does not guarantee a
   high grade, you should also score well on the other criteria.)
2. Correctness: Whether the Rocq definitions and lemmas correctly model the
   problem at hand.
3. Completeness: Whether all lemmas are proven (i.e., no lemmas are omitted and
   no proofs are finished with [admit] or [Admitted]).
4. Style: Whether the Rocq code follows sensible style guidelines (consistent
   indentation, proper use of parentheses, sensible variable names, proper use
   of implicit arguments, documentation where needed, etc.).
5. Effectiveness: Whether the definitions and proofs are carried out effectively
   (no redundant proof steps, no use of the induction tactic for lemmas that can
   be proved without induction).
*)

(* ########################################################################## *)
(** * Definitions: Syntax and interpreter *)
(* ########################################################################## *)

(** During the lectures, we have studied two styles of semantics: big step and
small step semantics. In this project, we take a look at yet another approach:
an interpreter. In the basic part, you have to prove an equivalence between
the semantics given by the interpreter and the big step semantics. *)

(** Our language is the same as the one from week 4 and 5; but we remove lambdas
and add let bindings as primitives instead. *)

Module base.

Inductive bin_op :=
  | AddOp
  | SubOp
  | LeOp
  | LtOp
  | EqOp.

Inductive val :=
  | VBool : bool -> val
  | VNat : nat -> val.

Inductive expr :=
  | EVar : string -> expr
  | EVal : val -> expr
  | ELet : string -> expr -> expr -> expr
  | EOp : bin_op -> expr -> expr -> expr
  | EIf : expr -> expr -> expr -> expr.

Definition eval_bin_op (op : bin_op) (v1 v2 : val) : option val :=
  match op, v1, v2 with
  | AddOp, VNat n1, VNat n2 => Some (VNat (n1 + n2))
  | SubOp, VNat n1, VNat n2 => Some (VNat (n1 - n2))
  | LeOp, VNat n1, VNat n2 => Some (VBool (Nat.leb n1 n2))
  | LtOp, VNat n1, VNat n2 => Some (VBool (Nat.ltb n1 n2))
  | EqOp, VNat n1, VNat n2 => Some (VBool (Nat.eqb n1 n2))
  | EqOp, VBool n1, VBool n2 => Some (VBool (Bool.eqb n1 n2))
  | _, _, _ => None
  end.

(** We define an interpreter as a function

  eval : stringmap val -> expr -> option val

The interpreter takes a variable environment [stringmap val] that assigns
values to all free variables in the expression. The interpreter returns [Some v]
if the expression successfully evaluates to [v], and it returns [None] if there
is an error. In particular, the interpreter returns [None] if the expression
has a free variable that is not bound by any [ELet]. *)

Fixpoint eval (st : stringmap val) (e : expr) : option val :=
  match e with
  | EVal v => Some v
  | EVar x => StringMap.lookup st x
  | ELet x e1 e2 =>
     match eval st e1 with
     | Some n1 => eval (StringMap.insert x n1 st) e2
     | None => None
     end
  | EOp op e1 e2 =>
     match eval st e1, eval st e2 with
     | Some v1, Some v2 => eval_bin_op op v1 v2
     | _,_ => None
     end
  | EIf e1 e2 e3 =>
     match eval st e1 with
     | Some (VBool true) => eval st e2
     | Some (VBool false) => eval st e3
     | _ => None
     end
  end.

(** To evaluate a closed expression we use [eval] in the empty environment. *)

Definition eval0 := eval StringMap.empty.

(** We also define a big step semantics as a relation in the same way we have
done in the homework of week 4 and week 5. The big step semantics does not keep
track of a variable environment. Instead, it immediately substitutes the
variables upon encountering an [ELet]. For this, we define the usual
substitution function [subst]. *)
(* Lemma test n : eval StringMap.empty (EVal v) = Some n -> big_step e n.
Lemma test n : eval (EVal v) = Some n -> big_step e n. *)
(* Proof. *)
Fixpoint subst (x : string) (w : val) (e : expr) : expr :=
  match e with
  | EVal _ => e
  | EVar y => if String.eq_dec y x then EVal w else EVar y
  | ELet y e1 e2 =>
     ELet y (subst x w e1) (if String.eq_dec y x then e2 else subst x w e2)
  | EOp op e1 e2 => EOp op (subst x w e1) (subst x w e2)
  | EIf e1 e2 e3 => EIf (subst x w e1) (subst x w e2) (subst x w e3)
  end.

Inductive big_step : expr -> val -> Prop :=
  | Val_big_step v :
     big_step (EVal v) v
  | Let_big_step y e1 v1 e2 v2 :
     big_step e1 v1 ->
     big_step (subst y v1 e2) v2 ->
     big_step (ELet y e1 e2) v2
  | Op_big_step e1 e2 op v1 v2 v :
     big_step e1 v1 ->
     big_step e2 v2 ->
     eval_bin_op op v1 v2 = Some v ->
     big_step (EOp op e1 e2) v 
  | If_big_step_true e1 e2 e3 v :
     big_step e1 (VBool true) ->
     big_step e2 v ->
     big_step (EIf e1 e2 e3) v
  | If_big_step_false e1 e2 e3 v :
     big_step e1 (VBool false) ->
     big_step e3 v ->
     big_step (EIf e1 e2 e3) v.


(* ########################################################################## *)
(** * Proof: Equivalence of the interpreter and big step semantics *)
(* ########################################################################## *)

(** Prove the following theorem that states that the big step semantics and
interpreter are equivalent in the sense that they assign the same return
values to expressions.

Important: This theorem involves function [eval0], which is defined in terms
of the recursive function [eval]. Since [eval0] itself is not recursive, it is
unlikely that you can prove this property directly by induction. You should
figure out a way how to state a generalized "helping" theorem that expresses an
equivalence between [eval] and [big_step]. You should prove that theorem first,
and then prove that the property about [eval0] follows as a consequence.

To state this "helping" theorem, you might need to introduce some auxilary
definitions. *)

Lemma eval_subst (x : string) (v : val) (e : expr) :
   forall st, eval (StringMap.insert x v st) e = eval st (subst x v e).
Proof.
  induction e; simpl; intros st; try done; try rewrite IHe1.
  - (* EVar *)
    destruct (String.eq_dec s x) as [->|Hne]; rewrite StringMap.lookup_insert; 
    [by rewrite String.eq_dec_eq| by rewrite String.eq_dec_neq].
  - (* ELet *)
    destruct (eval st (subst x v e1)); [|done].
    destruct (String.eq_dec s x) as [->|Hne]; rewrite StringMap.insert_insert.
    + by rewrite String.eq_dec_eq.
    + rewrite String.eq_dec_neq by done. apply IHe2.
  - (* EOp *)
    by rewrite IHe2.
  - (* EIf *)
    by destruct (eval st (subst x v e1)) as [[[]|]|].
Qed.

Lemma big_step_eval e n : big_step e n -> eval StringMap.empty e = Some n.
Proof.
  induction 1; simpl; try rewrite IHbig_step1; try done.
  + (* ELet *)
    by rewrite <-eval_subst in IHbig_step2.
  + (* EOp *)
    by rewrite IHbig_step2.
Qed.

Fixpoint subst_map (vs : stringmap val) (e : expr) : expr :=
  match e with
  | EVal _ => e
  | EVar y =>
     match StringMap.lookup vs y with
     | Some v => EVal v
     | None   => EVar y
     end
  | ELet y e1 e2 =>
     ELet y (subst_map vs e1) (subst_map (StringMap.delete y vs) e2)
  | EOp op e1 e2 =>
     EOp op (subst_map vs e1) (subst_map vs e2)
  | EIf e1 e2 e3 =>
     EIf (subst_map vs e1) (subst_map vs e2) (subst_map vs e3)
  end.

Lemma subst_map_subst_eq s v e st :
  subst_map st (subst s v e) = subst_map (StringMap.insert s v st) e.
Proof.
  revert st.
  induction e; intros st; simpl;try done;[..|f_equal; auto|f_equal; auto].
  - (* EVar*)
    rewrite StringMap.lookup_insert.
    destruct (String.eq_dec s0 s) as [->|Hne].
    + unfold subst_map. by destruct (String.eq_dec s s).
    + destruct (String.eq_dec s0 s); [done|].
      destruct (StringMap.lookup st s0) eqn:He; simpl; by rewrite He.
  - (* ELet *)
    destruct (String.eq_dec s0 s) as [->|Hne]; simpl;
    [destruct (String.eq_dec s s)|destruct (String.eq_dec s0 s)]; 
    try done; f_equal; try apply IHe1;rewrite StringMap.delete_insert;
    [by destruct (String.eq_dec s s)|by destruct (String.eq_dec s s0)].
Qed.

Lemma subst_map_subst s v e n st :
  big_step (subst_map st (subst s v e)) n <->
  big_step (subst_map (StringMap.insert s v st) e) n.
Proof.
  by rewrite subst_map_subst_eq. 
Qed.

Lemma subst_subst_map s v st e :
  subst s v (subst_map (StringMap.delete s st) e) = subst_map (StringMap.insert s v st) e.
Proof.
  revert st.
  induction e; intros st; simpl;try done. 
  (* [..|f_equal; auto|f_equal; auto]. *)
  - (* Evar *)
    rewrite StringMap.lookup_delete.
    destruct (String.eq_dec s0 s) as [->|Hne].
    + simpl. rewrite StringMap.lookup_insert.
      by destruct (String.eq_dec s s).
    + rewrite StringMap.lookup_insert.
      destruct (String.eq_dec s0 s) as [|]; [done|].
      destruct (StringMap.lookup st s0) eqn:Hlookup; simpl;by destruct (String.eq_dec s0 s).
  - (* ELet *)
    destruct (String.eq_dec s0 s) as [->|Hne];simpl; rewrite (IHe1 st);
    rewrite StringMap.delete_delete, StringMap.delete_insert.
     + destruct (String.eq_dec s s); try done.
     + destruct (String.eq_dec s s0); try done.
       by rewrite <-(IHe2 (StringMap.delete s0 st)).
  -by f_equal.
  -by f_equal.
Qed.

Lemma eval_big_step_if st e n :
  eval st e = Some n -> big_step (subst_map st e) n.
Proof. 
  revert n st. induction e; intros; simpl in *.
  - destruct (StringMap.lookup st s) eqn:Hst;simpl in H;[|done]. simplify_eq. apply Val_big_step.
  - inv H. apply Val_big_step.
  - destruct (eval st e1) eqn: He1; try discriminate.
    simpl. apply IHe1 in He1.
    eapply Let_big_step.
    + apply He1.
    + rewrite subst_subst_map.
      apply IHe2, H.
  - destruct (eval st e1) as [n1|] eqn:He1; try done. 
    destruct (eval st e2) as [n2|] eqn:He2; try done.
    eapply Op_big_step; [by apply IHe1| by apply IHe2| done].
  - destruct (eval st e1) as [n1|] eqn:He1; [|discriminate].
    destruct n1 as [n2|] eqn:n1eq ;try done.
    destruct n2 eqn:n2eq.
    + eapply If_big_step_true; [by apply IHe1|by apply IHe2].
    + eapply If_big_step_false; [by apply IHe1|by apply IHe3].
Qed.
  
Lemma subst_map_empty e : subst_map StringMap.empty e = e.
Proof.
  induction e; simpl;try done;[rewrite StringMap.delete_empty|..];f_equal; auto.
Qed.

Lemma eval_big_step e n : eval StringMap.empty e = Some n -> big_step e n.
Proof. 
  intros. rewrite <- (subst_map_empty e).
  by apply eval_big_step_if.
Qed.


Theorem eval0_big_step_iff e n : eval0 e = Some n <-> big_step e n.
Proof. 
  split.
  - apply eval_big_step.
  - apply big_step_eval.
Qed.



(* ########################################################################## *)
(** * Extensions *)
(* ########################################################################## *)

(** Carry out at least one of the extensions below. *)

(* ========================================================================== *)
(** ** Extension 1 (easy) *)
(* ========================================================================== *)

(** We have defined [eval] as a function, and it uses variable environments.
We have defined [big_step] as a relation, and it uses substitution.

Could we have defined [eval] with variable environments as an inductive relation
(i.e., [Inductive])?

- If you answer "yes", give the definition and prove that it is equivalent to
  [eval].
- If your answer is "no", explain what trouble we run into.

**)
(* yes, but only for succesful cases. 
Thus if eval returns none we do not have this in the inductive relation*)

Inductive eval_rel : stringmap val -> expr -> val -> Prop :=
  | EvalVal st v :
      eval_rel st (EVal v) v
  | EvalVar st x v :
      StringMap.lookup st x = Some v ->
      eval_rel st (EVar x) v
  | EvalLet st x e1 e2 v1 v2 :
      eval_rel st e1 v1 ->
      eval_rel (StringMap.insert x v1 st) e2 v2 ->
      eval_rel st (ELet x e1 e2) v2
  | EvalOp st op e1 e2 v1 v2 v :
      eval_rel st e1 v1 ->
      eval_rel st e2 v2 ->
      eval_bin_op op v1 v2 = Some v ->
      eval_rel st (EOp op e1 e2) v
  | EvalIfTrue st e1 e2 e3 v :
      eval_rel st e1 (VBool true) ->
      eval_rel st e2 v ->
      eval_rel st (EIf e1 e2 e3) v
  | EvalIfFalse st e1 e2 e3 v :
      eval_rel st e1 (VBool false) ->
      eval_rel st e3 v ->
      eval_rel st (EIf e1 e2 e3) v.


Lemma eval_rel_iff (st : stringmap val) (e : expr) (v : val) :
  eval_rel st e v <-> eval st e = Some v.
Proof.
  split.
  - (* eval_rel -> eval *)
    induction 1; simpl;[done|done|..];
    rewrite IHeval_rel1;
    by rewrite IHeval_rel2.
  - (* eval -> eval_rel *)
    revert st v.
    induction e; intros; simpl in *.
    + (* EVar *)
      by apply EvalVar.
    + (* EVal *)
      simplify_eq. apply EvalVal.
    + (* ELet *)
      destruct (eval st e1) eqn:He1; [|done].
      apply EvalLet with (v1 := v0);
      [by apply IHe1|by apply IHe2].
    + (* EOp *)
      destruct (eval st e1) eqn:He1; [|done].
      destruct (eval st e2) eqn:He2; [|done].
      eapply EvalOp;
      [by apply IHe1|by apply IHe2|done].
    + (* EIf *)
      destruct (eval st e1) eqn:He1; [|done].
      destruct v0 as [b|]; [|done].
      destruct b.
      * apply EvalIfTrue ;[by apply IHe1|by apply IHe2].
      * apply EvalIfFalse;[by apply IHe1|by apply IHe3].
Qed.
(** Could we have defined [big_step] with substitution as a recursive function
(i.e., [Fixpoint])?

- If you answer "yes", give the definition and prove that it is equivalent to
  [big_step].
- If your answer is "no", explain what trouble we run into. *)
(*no, the implementation below for example gives a problem with recursion to subst.
 This is a problem because subst does not nessecarily decrease 
 and thus rocq does not accept it.*)
(* 
Fixpoint big_step_fn (e : expr) : option val :=
  match e with
  | EVal v => Some v
  | EVar _ => None
  | ELet x e1 e2 =>
      match big_step_fn e1 with
      | Some v1 => big_step_fn (subst x v1 e2)  (* ← NOT a subterm of e! *)
      | None => None
      end
  | EOp op e1 e2 =>
      match big_step_fn e1, big_step_fn e2 with
      | Some v1, Some v2 => eval_bin_op op v1 v2
      | _, _ => None
      end
  | EIf e1 e2 e3 =>
      match big_step_fn e1 with
      | Some (VBool true)  => big_step_fn e2
      | Some (VBool false) => big_step_fn e3
      | _ => None
      end
  end.
*)


(* ========================================================================== *)
(** ** Extension 2 (moderate) *)
(* ========================================================================== *)

(** Define a type system for the language and prove a type soundness result for
your interpreter. That is, prove that if an expression is well-typed [eval0]
always returns a [Some].

Important: You should prove the result directly for [eval] instead of deriving
the result through equivalence with a big- or small-step semantics.

Hint: A key ingredient of the proof is a definition stating that the variable
environment [st] is well-typed. *)



Inductive ty :=
  | TNat : ty
  | TBool : ty
  | TFun : ty -> ty -> ty.

Inductive bin_op_typed : bin_op -> ty -> ty -> ty -> Prop :=
  | AddOp_typed :
     bin_op_typed AddOp TNat TNat TNat
  | SubOp_typed :
     bin_op_typed SubOp TNat TNat TNat
  | LeOp_typed :
     bin_op_typed LeOp TNat TNat TBool
  | LtOp_typed :
     bin_op_typed LtOp TNat TNat TBool
  | EqOp_Nat_typed :
     bin_op_typed EqOp TNat TNat TBool
  | EqOp_Bool_typed :
     bin_op_typed EqOp TBool TBool TBool.


Inductive typed : stringmap ty -> expr -> ty -> Prop :=
  | Val_typed Gamma v A :
     val_typed v A ->
     typed Gamma (EVal v) A
  | Var_typed Gamma x A :
     StringMap.lookup Gamma x = Some A ->
     typed Gamma (EVar x) A
  | Let_typed Gamma x e1 e2 A1 B :
    typed Gamma e1 A1 ->
    typed (StringMap.insert x A1 Gamma) e2 B ->
    typed Gamma (ELet x e1 e2) B
  | Op_typed Gamma op e1 e2 A1 A2 B :
     bin_op_typed op A1 A2 B ->
     typed Gamma e1 A1 ->
     typed Gamma e2 A2 ->
     typed Gamma (EOp op e1 e2) B
  | If_typed Gamma e1 e2 e3 B :
     typed Gamma e1 TBool ->
     typed Gamma e2 B ->
     typed Gamma e3 B ->
     typed Gamma (EIf e1 e2 e3) B
with val_typed : val -> ty -> Prop :=
  | Bool_val_typed b :
     val_typed (VBool b) TBool
  | Nat_val_typed n :
     val_typed (VNat n) TNat.



Definition env_typed (st : stringmap val) (Gamma : stringmap ty) : Prop :=
  forall x A, StringMap.lookup Gamma x = Some A ->
  exists v, StringMap.lookup st x = Some v /\ val_typed v A.

Lemma eval_bin_op_typed op v1 v2 A1 A2 B :
  bin_op_typed op A1 A2 B ->
  val_typed v1 A1 ->
  val_typed v2 A2 ->
  exists v, eval_bin_op op v1 v2 = Some v /\ val_typed v B.
Proof. 
  intros Hop Hv1 Hv2.
  inv Hop; inv Hv1; inv Hv2; simpl;
  eexists; split; try done; constructor.
Qed.

Lemma env_typed_empty : env_typed StringMap.empty StringMap.empty.
Proof.
  intros x A. by rewrite StringMap.lookup_empty.
Qed.

Lemma env_typed_insert st Gamma x v A :
  env_typed st Gamma ->
  val_typed v A ->
  env_typed (StringMap.insert x v st) (StringMap.insert x A Gamma).
Proof.
  intros Henv Hv x' A'.
  rewrite StringMap.lookup_insert.
  destruct (String.eq_dec x' x) as [->|Hne].
  - intros [= <-]. exists v. StringMap.map_solver. 
  - intros Hlookup. destruct (Henv x' A' Hlookup) as [v' [Hlookup' Htyped]].
    exists v'. StringMap.map_solver. 
Qed.

Lemma typed_eval_some_gen (Gamma : stringmap ty) (st : stringmap val) e A :
  env_typed st Gamma ->
  typed Gamma e A ->
  exists v, eval st e = Some v /\ val_typed v A.
Proof.
  intros Henv Htyped.
  revert st Henv.
  induction Htyped; intros st Henv; simpl.
  - (* EVal *)
    by exists v.
  - (* EVar *)
    destruct (Henv x A H) as [v [Hlookup Hval]].
    by exists v.
  - (* ELet *)
    destruct (IHHtyped1 st Henv) as [v1 [He1 Hv1]].
    rewrite He1.
    apply IHHtyped2.
    by apply env_typed_insert.
  - (* EOp *)
    destruct (IHHtyped1 st Henv) as [v1 [He1 Hv1]].
    destruct (IHHtyped2 st Henv) as [v2 [He2 Hv2]].
    rewrite He1, He2.
    by apply eval_bin_op_typed with A1 A2.
  - (* EIf *)
    destruct (IHHtyped1 st Henv) as [v1 [He1 Hv1]].
    rewrite He1.
    inv Hv1.
    destruct b.
    + by apply IHHtyped2.
    + by apply IHHtyped3. 
Qed.

Lemma typed_eval_some e A :
  typed StringMap.empty e A -> exists v, eval StringMap.empty e = Some v.
Proof.
  intros Htyped.
  apply (typed_eval_some_gen StringMap.empty StringMap.empty) in Htyped;
  [|apply env_typed_empty].
  destruct Htyped as [v [He _]].
  by exists v.
Qed.

Theorem typed_eval0_some e A:
typed StringMap.empty e A -> exists v, eval0 e = Some v.
Proof.
  intros H. by apply (typed_eval_some _ A).
Qed. 

End base.


(* ========================================================================== *)
(** ** Extension 3 (moderate) *)
(* ========================================================================== *)

(** Add references to the language. You can obtain a big step semantics by
taking the small step semantics from week 6 as inspiration. You should design
your own solution for adapting the interpreter [eval]. Adapt the equivalence
proof to show that your new big step semantics and interpreter are equivalent. *)

Module ref.
  Inductive bin_op :=
  | AddOp
  | SubOp
  | LeOp
  | LtOp
  | EqOp.

Inductive val :=
  | VBool : bool -> val
  | VNat : nat -> val
  | VLoc : nat -> val.

Inductive expr :=
  | EVar : string -> expr
  | EVal : val -> expr
  | ELet : string -> expr -> expr -> expr
  | EOp : bin_op -> expr -> expr -> expr
  | EIf : expr -> expr -> expr -> expr
  | EAlloc : expr -> expr 
  | ELoad : expr -> expr 
  | EStore : expr -> expr -> expr.

Definition eval_bin_op (op : bin_op) (v1 v2 : val) : option val :=
  match op, v1, v2 with
  | AddOp, VNat n1, VNat n2 => Some (VNat (n1 + n2))
  | SubOp, VNat n1, VNat n2 => Some (VNat (n1 - n2))
  | LeOp, VNat n1, VNat n2 => Some (VBool (Nat.leb n1 n2))
  | LtOp, VNat n1, VNat n2 => Some (VBool (Nat.ltb n1 n2))
  | EqOp, VNat n1, VNat n2 => Some (VBool (Nat.eqb n1 n2))
  | EqOp, VBool n1, VBool n2 => Some (VBool (Bool.eqb n1 n2))
  | EqOp, VLoc l1, VLoc l2 => Some (VBool (Nat.eqb l1 l2))
  | _, _, _ => None
  end.

Fixpoint subst (x : string) (w : val) (e : expr) : expr :=
  match e with
  | EVal _ => e
  | EVar y => if String.eq_dec y x then EVal w else EVar y
  | ELet y e1 e2 =>
     ELet y (subst x w e1) (if String.eq_dec y x then e2 else subst x w e2)
  | EOp op e1 e2 => EOp op (subst x w e1) (subst x w e2)
  | EIf e1 e2 e3 => EIf (subst x w e1) (subst x w e2) (subst x w e3)
  | EAlloc e => EAlloc (subst x w e) 
  | ELoad e => ELoad (subst x w e) 
  | EStore e1 e2 => EStore (subst x w e1) (subst x w e2) 
  end.

Notation heap := (natmap val).

Inductive big_step : heap -> expr -> heap -> val -> Prop :=
  | Val_big_step h v :
      big_step h (EVal v) h v
  | Let_big_step h h' h'' y e1 v1 e2 v2 :
      big_step h  e1               h'  v1 ->
      big_step h' (subst y v1 e2)  h'' v2 ->
      big_step h  (ELet y e1 e2)   h'' v2
  | Op_big_step h h' h'' op e1 e2 v1 v2 v :
      big_step h  e1 h'  v1 ->
      big_step h' e2 h'' v2 ->
      eval_bin_op op v1 v2 = Some v ->
      big_step h (EOp op e1 e2) h'' v
  | If_big_step_true h h' h'' e1 e2 e3 v :
      big_step h  e1 h'  (VBool true) ->
      big_step h' e2 h'' v ->
      big_step h (EIf e1 e2 e3) h'' v
  | If_big_step_false h h' h'' e1 e2 e3 v :
      big_step h  e1 h'  (VBool false) ->
      big_step h' e3 h'' v ->
      big_step h (EIf e1 e2 e3) h'' v
  | Alloc_big_step h h' e v :
    big_step h e h' v ->
    big_step h (EAlloc e)
               (NatMap.insert (NatMap.fresh h') v h')
               (VLoc (NatMap.fresh h'))
  | Load_big_step h h' e l v :
      big_step h e h' (VLoc l) ->
      NatMap.lookup h' l = Some v ->
      big_step h (ELoad e) h' v
  | Store_big_step h h' h'' e1 e2 l v :
      NatMap.lookup h l <> None ->
      big_step h  e1 h'  (VLoc l) ->
      big_step h' e2 h'' v ->
      big_step h (EStore e1 e2) (NatMap.insert l v h'') (VLoc l).

Fixpoint eval (st : stringmap val) (h : heap) (e : expr)
    : option (heap * val) :=
  match e with
  | EVal v => Some (h, v)
  | EVar x =>
      match StringMap.lookup st x with
      | Some v => Some (h, v)
      | None   => None
      end
  | ELet x e1 e2 =>
      match eval st h e1 with
      | Some (h', v1) => eval (StringMap.insert x v1 st) h' e2
      | None          => None
      end
  | EOp op e1 e2 =>
      match eval st h e1 with
      | Some (h', v1) =>
          match eval st h' e2 with
          | Some (h'', v2) => 
              match eval_bin_op op v1 v2 with
              | Some v => Some (h'', v)
              | None   => None
              end
          | None => None
          end
      | None => None
      end
  | EIf e1 e2 e3 =>
      match eval st h e1 with
      | Some (h', VBool true)  => eval st h' e2
      | Some (h', VBool false) => eval st h' e3
      | _                      => None
      end
  | EAlloc e1 =>
      match eval st h e1 with
      | Some (h', v) =>
          let l := NatMap.fresh h' in
          Some (NatMap.insert l v h', VLoc l)
      | None => None
      end
  | ELoad e1 =>
      match eval st h e1 with
      | Some (h', VLoc l) =>
          match NatMap.lookup h' l with
          | Some v => Some (h', v)
          | None   => None
          end
      | _ => None
      end
  (* | EStore e1 e2 =>
      match eval st h e1 with
      | Some (h', VLoc l) =>
          match eval st h' e2 with
          | Some (h'', v) => Some (NatMap.insert l v h'', VLoc l)
          | None          => None
          end
      | _ => None
      end
  end. *)
 
  | EStore e1 e2 =>
      match eval st h e1 with
      | Some (h', VLoc l) =>
          match eval st h' e2 with
          | Some (h'', v) =>
            match (NatMap.lookup h l) with
            | Some  v' => Some (NatMap.insert l v h'', VLoc l)
            | None            => None
            end
          | None          => None
          end
      | _ => None
      end
  end.

Definition eval0 (e : expr) : option (heap * val) :=
  eval StringMap.empty NatMap.empty e.

Lemma eval_subst (x : string) (v : val) (e : expr) :
  forall st h,
    eval (StringMap.insert x v st) h e = eval st h (subst x v e).
Proof.
  induction e; simpl; intros st h; try done.
  - (* EVar *)
    destruct (String.eq_dec s x) as [->|Hne];
      rewrite StringMap.lookup_insert;
      [by rewrite String.eq_dec_eq | by rewrite String.eq_dec_neq].
  - (* ELet *)
    rewrite IHe1.
    destruct (eval st h (subst x v e1)) as [[]|]; [|done].
    destruct (String.eq_dec s x) as [->|Hne];
      rewrite StringMap.insert_insert;
      [by rewrite String.eq_dec_eq
      |rewrite String.eq_dec_neq by done; apply IHe2].
  - (* EOp *)
    rewrite IHe1.
    destruct (eval st h (subst x v e1)) as [[]|]; [|done].
    by rewrite IHe2.
  - (* EIf *)
    rewrite IHe1.
    destruct (eval st h (subst x v e1)) as [[? []]|]; try done.
    by destruct b. 
  - (* EAlloc *)
    by rewrite IHe.
  - (* ELoad *)
    rewrite IHe.
    by destruct (eval st h (subst x v e)) as [[? []]|].
  - (* EStore *)
    rewrite IHe1.
    destruct (eval st h (subst x v e1)) as [[? []]|]; try done.
    by rewrite IHe2.
Qed.

Lemma big_step_eval h e h' v :
  big_step h e h' v ->
  eval StringMap.empty h e = Some (h', v).
Proof.
  induction 1; simpl; try rewrite IHbig_step1; try done.
  - (* ELet *)
    by rewrite eval_subst.
  - (* EOp *)
    by rewrite IHbig_step2, H1.
  - (* EAlloc *)
    rewrite IHbig_step. f_equal.
  - (* ELoad *)
    by rewrite IHbig_step, H0.
  - (* EStore *)
    
    rewrite IHbig_step2.
    by destruct (NatMap.lookup h l).
Qed.

Fixpoint subst_map (vs : stringmap val) (e : expr) : expr :=
  match e with
  | EVal _        => e
  | EVar y        =>
      match StringMap.lookup vs y with
      | Some v => EVal v
      | None   => EVar y
      end
  | ELet y e1 e2  =>
      ELet y (subst_map vs e1) (subst_map (StringMap.delete y vs) e2)
  | EOp op e1 e2  => EOp op (subst_map vs e1) (subst_map vs e2)
  | EIf e1 e2 e3  => EIf (subst_map vs e1) (subst_map vs e2) (subst_map vs e3)
  | EAlloc e1     => EAlloc (subst_map vs e1)
  | ELoad  e1     => ELoad  (subst_map vs e1)
  | EStore e1 e2  => EStore (subst_map vs e1) (subst_map vs e2)
  end.
 
Lemma subst_map_empty e : subst_map StringMap.empty e = e.
Proof.
  induction e; simpl; try done;
    [rewrite StringMap.delete_empty|..]; f_equal; auto.
Qed.
 
Lemma subst_map_subst_eq s v e st :
  subst_map st (subst s v e) = subst_map (StringMap.insert s v st) e.
Proof.
  revert st.
  induction e; intros st; simpl; try done; [..|f_equal; auto|f_equal; auto
    |f_equal; auto|f_equal; auto].
  - (* EVar *)
    rewrite StringMap.lookup_insert.
    destruct (String.eq_dec s0 s) as [->|Hne].
    + by destruct (String.eq_dec s s).
    + destruct (String.eq_dec s0 s); [done|].
      destruct (StringMap.lookup st s0) eqn:He; simpl; by rewrite He.
  - (* ELet *)
    destruct (String.eq_dec s0 s) as [->|Hne]; simpl;
      [destruct (String.eq_dec s s)|destruct (String.eq_dec s0 s)];
      try done; f_equal; try apply IHe1;
      rewrite StringMap.delete_insert;
      [by destruct (String.eq_dec s s)|by destruct (String.eq_dec s s0)].
  -f_equal;[apply IHe1| apply IHe2].
Qed.
 
Lemma subst_subst_map s v st e :
  subst s v (subst_map (StringMap.delete s st) e) =
  subst_map (StringMap.insert s v st) e.
Proof.
  revert st.
  induction e; intros st; simpl; try done; try (f_equal; auto).
  - (* EVar *)
    rewrite StringMap.lookup_delete.
    destruct (String.eq_dec s0 s) as [->|Hne].
    + simpl. rewrite StringMap.lookup_insert.
      by destruct (String.eq_dec s s).
    + rewrite StringMap.lookup_insert.
      destruct (String.eq_dec s0 s); [done|].
      destruct (StringMap.lookup st s0) eqn:Hlookup; simpl;
      by destruct (String.eq_dec s0 s).
  - (* ELet *)
    destruct (String.eq_dec s0 s) as [->|Hne]; simpl;
    [destruct (String.eq_dec s s)|destruct (String.eq_dec s0 s)];
    try done; f_equal; try apply IHe1;
    rewrite StringMap.delete_insert, StringMap.delete_delete;
    [by destruct (String.eq_dec s s)|by destruct (String.eq_dec s s0)].
Qed.

Lemma eval_big_step_if  h e h' v :
  forall st, eval st h e = Some (h', v) ->
  big_step h (subst_map st e) h' v.
Proof.
  revert h h' v.
  induction e; intros h h'; 
  simpl in * ;
  intros.
  - (* EVar *)
    destruct (StringMap.lookup st s) eqn:Hst; [|done]. inv H.
    apply Val_big_step.
  - (* EVal *)
    inv H. apply Val_big_step.
  - (* ELet *)
    destruct (eval st h e1) as [[h1 v1]|] eqn:He1; [|done].
    simpl. eapply Let_big_step.
    + by apply IHe1.
    + rewrite subst_subst_map. apply IHe2,H.
  - (* EOp *)
    destruct (eval st h e1) as [[h1 v1]|] eqn:He1; [|done].
    destruct (eval st h1 e2) as [[h2 v2]|] eqn:He2; [|done].
    destruct (eval_bin_op b v1 v2) eqn:Hop; [|done].
    simplify_eq.
    eapply Op_big_step; [by apply IHe1|by apply IHe2|done].
  - (* EIf *)
    destruct (eval st h e1) as [[h1 v1]|] eqn:He1; [|done].
    destruct v1 as [b | | ]; [|done|done].
    destruct b.
    + eapply If_big_step_true; [by apply IHe1|by apply IHe2].
    + eapply If_big_step_false; [by apply IHe1|by apply IHe3].
  - (* EAlloc *)
    destruct (eval st h e) as [[h1 v1]|] eqn:He; [|done].
    simplify_eq.
    by apply Alloc_big_step, IHe.
  - (* ELoad *)
    destruct (eval st h e) as [[h1 []]|] eqn:He; try done.
    destruct (NatMap.lookup h1 n) eqn:Hl; [|done].
    simplify_eq.
    eapply Load_big_step; [by apply IHe|done].
  - (* EStore *)
    destruct (eval st h e1) as [[h1 []]|] eqn:He1; try done.
    destruct (eval st h1 e2) as [[h2 v2]|] eqn:He2; [|done].
    destruct (NatMap.lookup h n) eqn:Hhn.
    +simplify_eq.
     eapply Store_big_step; [congruence | by apply IHe1|by apply IHe2].
    +discriminate.
Qed.
 
Lemma eval_big_step h e h' v :
  eval StringMap.empty h e = Some (h', v) -> big_step h e h' v.
Proof.
  intros H. rewrite <-(subst_map_empty e). by apply eval_big_step_if.
Qed.

 

Theorem eval0_big_step_iff e h v :
  eval0 e = Some (h, v) <-> big_step NatMap.empty e h v.
Proof.
  split.
  - apply eval_big_step.
  - apply big_step_eval.
Qed.

End ref.

(* ========================================================================== *)
(** ** Extension 4 (difficult) *)
(* ========================================================================== *)

(** Extend the language with lambdas (since the interpreter does not use
substitution, you need to think carefully how to represent closures). The
language extended with lambdas is no longer terminating (you can implement the
Ω combinator or a fixpoint combinator).

- Explain why we can no longer define the semantics as a function
  [eval : stringmap val -> expr -> option val].
- Explain why we can still define the semantics as a relation
  [big_step : expr -> val -> Prop] (we have done that in week 4 and week 5).

Instead we could define [eval_fuel : stringmap val -> nat -> expr -> result],
where the [nat] gives a so called "fuel" that ensures that the number of steps
is bounded. The return type [result] is defined as follows: *)

(**Inductive result :=
  | OutOfFuel : result
  | Stuck : result
  | Terminates : val -> result.**)

(** This function executes the expression, and returns [OutOfFuel] if the [nat]
was not big enough. It returns [Stuck] if there is an error (say, [true + 10]),
and [Terminates v] if the expression has result [v].

Define [eval_fuel] and prove its equivalence with your [big_step] semantics.
Think carefully about how to state the equivalence (how should the fuel appear
in the theorem statement?). *)
