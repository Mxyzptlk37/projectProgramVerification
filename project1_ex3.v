From pv Require Import library.

(*
  Student 1: Bas Schram (s1077289)
  Student 2: Merijn Spitters (S1075318)
*)

(* ========================================================================== *)
(** ** Extension 3 (moderate) *)
(* ========================================================================== *)

(** Add references to the language. You can obtain a big step semantics by
taking the small step semantics from week 6 as inspiration. You should design
your own solution for adapting the interpreter [eval]. Adapt the equivalence
proof to show that your new big step semantics and interpreter are equivalent. *)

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
  | EStore e1 e2 =>
      match eval st h e1 with
      | Some (h', VLoc l) =>
          match eval st h' e2 with
          | Some (h'', v) => Some (NatMap.insert l v h'', VLoc l)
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
    destruct b; [apply IHe2 | apply IHe3].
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
(* Create HintDb  *)
Lemma big_step_eval h e h' v :
  big_step h e h' v ->
  eval StringMap.empty h e = Some (h', v).
Proof.
  induction 1; simpl; [done|..].
  - (* ELet *)
    by rewrite IHbig_step1, eval_subst.
  - (* EOp *)
    by rewrite IHbig_step1, IHbig_step2, H1.
  - (* EIf true *)
    by rewrite IHbig_step1.
  - (* EIf false *)
    by rewrite IHbig_step1.
  - (* EAlloc *)
    rewrite IHbig_step. f_equal.
  - (* ELoad *)
    by rewrite IHbig_step, H0.
  - (* EStore *)
    by rewrite IHbig_step1, IHbig_step2.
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
  induction e; intros st; simpl; try done; [..|f_equal; auto|f_equal; auto
    |f_equal; auto|f_equal; auto].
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
  - f_equal;[apply IHe1| apply IHe2].
Qed.

Lemma eval_big_step_if  h e h' v :
  forall st, eval st h e = Some (h', v) ->
  big_step h (subst_map st e) h' v.
Proof.
  revert h h' v.
  induction e; intros h h'; simpl in *;intros. 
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
    simplify_eq.
    eapply Store_big_step; [by apply IHe1|by apply IHe2].
Qed.
 
Lemma eval_big_step h e h' v :
  eval StringMap.empty h e = Some (h', v) -> big_step h e h' v.
Proof.
  intros H. rewrite <-(subst_map_empty e). by apply eval_big_step_if.
Qed.

Lemma eval_big_step_iff h e h' v :
  eval StringMap.empty h e = Some (h', v) <-> big_step h e h' v.
Proof.
  split.
  - apply eval_big_step.
  - apply big_step_eval.
Qed.
 

Theorem eval0_big_step_iff e h v :
  eval0 e = Some (h, v) <-> big_step NatMap.empty e h v.
Proof.
  apply eval_big_step_iff.
Qed.