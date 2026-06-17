From pv Require Export week8.
Inductive bin_op :=
  | AddOp
  | SubOp
  | MulOp
  | LeOp
  | LtOp
  | EqOp.

Inductive expr :=
  | EVar : string -> expr
  | ELam : string -> expr -> expr
  | ERec : string -> string -> expr -> expr (* NEW *)
  | EApp : expr -> expr -> expr
  | EOp : bin_op -> expr -> expr -> expr
  | EPair : expr -> expr -> expr (* NEW *)
  | EFst : expr -> expr (* NEW *)
  | ESnd : expr -> expr (* NEW *)
  | EIf : expr -> expr -> expr -> expr
  | ESeq : expr -> expr -> expr (* NEW *)
  | EAlloc : expr -> expr
  | ELoad : expr -> expr
  | EStore : expr -> expr -> expr
  | EFree : expr -> expr (* NEW *)
  | ETryCatch : expr -> expr -> expr
  | EThrow : expr -> expr
  | EVal : val -> expr
with val :=
  | VUnit : val
  | VBool : bool -> val
  | VNat : nat -> val
  | VLam : string -> expr -> val
  | VRec : string -> string -> expr -> val (* NEW *)
  | VPair : val -> val -> val (* NEW *)
  | VLoc : loc -> val.

Inductive res :=
  | error: val -> res 
  | succes: val -> res.

Fixpoint subst (x : string) (w : val) (e : expr) : expr :=
  match e with
  | EVal _ => e
  | EVar y => if String.eq_dec y x then EVal w else EVar y
  | ELam y e => if String.eq_dec y x then ELam y e else ELam y (subst x w e)
  | ERec f y e =>
     if String.eq_dec y x then ERec f y e else
     if String.eq_dec f x then ERec f y e else ERec f y (subst x w e)
  | EApp e1 e2 => EApp (subst x w e1) (subst x w e2)
  | EOp op e1 e2 => EOp op (subst x w e1) (subst x w e2)
  | EPair e1 e2 => EPair (subst x w e1) (subst x w e2)

  | EFst e => EFst (subst x w e)
  | ESnd e => ESnd (subst x w e)
  | EIf e1 e2 e3 => EIf (subst x w e1) (subst x w e2) (subst x w e3)
  | ESeq e1 e2 => ESeq (subst x w e1) (subst x w e2)
  | EAlloc e => EAlloc (subst x w e)
  | EStore e1 e2 => EStore (subst x w e1) (subst x w e2)
  | ELoad e => ELoad (subst x w e)
  | EFree e => EFree (subst x w e)
  | EThrow e => EThrow (subst x w e)
  | ETryCatch e1 e2 => ETryCatch (subst x w e1) (subst x w e2)
  end.

Definition eval_bin_op (op : bin_op) (v1 v2 : val) : option val :=
  match op, v1, v2 with
  | AddOp, VNat n1, VNat n2 => Some (VNat (n1 + n2))
  | SubOp, VNat n1, VNat n2 => Some (VNat (n1 - n2))
  | MulOp, VNat n1, VNat n2 => Some (VNat (n1 * n2))
  | LeOp, VNat n1, VNat n2 => Some (VBool (Nat.leb n1 n2))
  | LtOp, VNat n1, VNat n2 => Some (VBool (Nat.ltb n1 n2))
  | EqOp, VUnit, VUnit => Some (VBool true)
  | EqOp, VNat n1, VNat n2 => Some (VBool (Nat.eqb n1 n2))
  | EqOp, VBool n1, VBool n2 => Some (VBool (Bool.eqb n1 n2))
  | EqOp, VLoc l1, VLoc l2 => Some (VBool (Nat.eqb l1 l2))
  | _, _, _ => None
  end.

Notation heap := (natmap val).
Import NatMap.

Inductive big_step : expr -> heap -> res -> heap -> Prop :=
  | Val_big_step h v :
     big_step (EVal v) h (succes v) h
  | Lam_big_step h y e :
     big_step (ELam y e) h (succes(VLam y e)) h
  | Rec_big_step h f y e :
     big_step (ERec f y e) h (succes(VRec f y e)) h
  | App_big_step h1 h2 h3 h4 y e1 e1' e2 v2 r :
     big_step e2 h1 (succes v2) h2 ->
     big_step e1 h2 (succes(VLam y e1')) h3 ->
     big_step (subst y v2 e1') h3 r h4 ->
     big_step (EApp e1 e2) h1 r h4
  | App_error_big_step1 h1 h2 e1 e2 v  :
     big_step e2 h1 (error v) h2 ->
     big_step (EApp e1 e2) h1 (error v) h2
  | App_error_big_step2 h1 h2 h3 e1 e2 v2 v :
     big_step e2 h1 (succes v2) h2 ->
     big_step e1 h2 (error v) h3 ->
     big_step (EApp e1 e2) h1 (error v) h3
  | AppRec_big_step h1 h2 h3 h4 f y e1 e1' e2 v2 r :
     big_step e2 h1 (succes v2) h2 ->
     big_step e1 h2 (succes(VRec f y e1')) h3 ->
     big_step (subst y v2 (subst f (VRec f y e1') e1')) h3 r h4 ->
     big_step (EApp e1 e2) h1 r h4
  | Op_big_step h1 h2 h3 e1 e2 op v1 v2 v :
     big_step e2 h1 (succes v2) h2 ->
     big_step e1 h2 (succes v1) h3 ->
     eval_bin_op op v1 v2 = Some v ->
     big_step (EOp op e1 e2) h1 (succes v) h3
  | Op_error_big_step1 h1 h2 e1 e2 op v :
     big_step e2 h1 (error v) h2 ->
     big_step (EOp op e1 e2) h1 (error v) h2
  | Op_error_big_step2 h1 h2 h3 e1 e2 op  v2 v :
     big_step e2 h1 (succes v2) h2 ->
     big_step e1 h2 (error v) h3 ->
     big_step (EOp op e1 e2) h1 (error v) h3
  | Pair_big_step h1 h2 h3 e1 e2 v1 v2 :
     big_step e2 h1 (succes v2) h2 ->
     big_step e1 h2 (succes v1) h3 ->
     big_step (EPair e1 e2) h1 (succes (VPair v1 v2)) h3
  | Pair_error_big_step1 h1 h2 e1 e2 v:
     big_step e2 h1 (error v) h2->
     big_step (EPair e1 e2) h1 (error v) h2
  | Pair_error_big_step2 h1 h2 h3 e1 e2 v1 v2:
     big_step e2 h1 (succes v2) h2 ->
     big_step e1 h2 (error v1) h3 ->
     big_step (EPair e1 e2) h1 (error v1) h3
  | Fst_big_step h1 h2 e v1 v2 :
     big_step e h1 (succes (VPair v1 v2)) h2 ->
     big_step (EFst e) h1 (succes v1) h2
  | Fst_error_big_step h1 h2 e v :
     big_step e h1 (error v) h2 ->
     big_step (EFst e) h1 (error v) h2
  | Snd_big_step h1 h2 e v1 v2 :
     big_step e h1 (succes(VPair v1 v2)) h2 ->
     big_step (ESnd e) h1 (succes v2) h2
  | Snd_error_big_step h1 h2 e v :
     big_step e h1 (error v) h2 ->
     big_step (ESnd e) h1 (error v) h2
  | If_big_step_true h1 h2 h3 e1 e2 e3 r :
     big_step e1 h1 (succes (VBool true)) h2 ->
     big_step e2 h2 r h3 ->
     big_step (EIf e1 e2 e3) h1 r h3
  | If_big_step_false h1 h2 h3 e1 e2 e3 r :
     big_step e1 h1 (succes (VBool false)) h2 ->
     big_step e3 h2 r h3 ->
     big_step (EIf e1 e2 e3) h1 r h3
  | If_error_big_step h1 h2 v e1 e2 e3:
     big_step e1 h1 (error v) h2 -> 
     big_step (EIf e1 e2 e3) h1 (error v) h2 
  | Seq_big_step h1 h2 h3 e1 e2 v1 r :
     big_step e1 h1 (succes v1) h2 ->
     big_step e2 h2 r h3 ->
     big_step (ESeq e1 e2) h1 r h3
  | Seq_error_big_step h1 h2 e1 e2 v  :
     big_step e1 h1 (error v) h2 ->
     big_step (ESeq e1 e2) h1 (error v) h2
  | Alloc_big_step h1 h2 e v :
     big_step e h1 (succes v) h2 ->
     (** We use [fresh] to pick an unused location *)
     big_step (EAlloc e) h1 (succes (VLoc (fresh h2))) (insert (fresh h2) v h2)
  | Alloc_error_big_step h1 h2 e v :
     big_step e h1 (error v) h2 ->
     big_step (EAlloc e) h1 (error v) h2
  | Load_big_step h1 h2 e l v :
     big_step e h1 (succes(VLoc l)) h2 ->
     lookup h2 l = Some v ->
     big_step (ELoad e) h1 (succes v) h2
  | Load_error_big_step h1 h2 e v :
     big_step e h1 (error v) h2 ->
     big_step (ELoad e) h1 (error v) h2
  | Store_big_step h1 h2 h3 e1 e2 l v :
     big_step e2 h1 (succes v) h2 ->
     big_step e1 h2 (succes (VLoc l)) h3 ->
     lookup h3 l <> None ->
     (** Make sure that we only assign to locations that actually exist! *)
     big_step (EStore e1 e2) h1 (succes (VLoc l)) (insert l v h3)
  | Store_error_big_step1 h1 h2 e1 e2 v :
     big_step e2 h1 (error v) h2 ->
     big_step (EStore e1 e2) h1 (error v) h2
  | Store_error_big_step2 h1 h2 h3 e1 e2 v v1:
     big_step e2 h1 (succes v1) h2 ->
     big_step e1 h2 (error v) h3 ->
     big_step (EStore e1 e2) h1 (error v) h3
  | Free_big_step h1 h2 e l v :
     big_step e h1 (succes (VLoc l)) h2 ->
     lookup h2 l = Some v ->
     (** Make sure that we only free locations that actually exist! *)
     big_step (EFree e) h1 (succes v) (delete l h2)
  | Free_error_big_step h1 h2  e v:
     big_step e h1 (error v) h2 ->
     big_step (EFree e) h1 (error v) h2
  | Throw_big_step h1 h2 e v :
    big_step e h1 (succes v) h2 ->
    big_step (EThrow e) h1 (error v) h2
  | Throw_error_big_step h1 h2 e v :
    big_step e h1 (error v) h2 ->
    big_step (EThrow e) h1 (error v) h2
  | TryCatch_succes_big_step h1 h2 e1 e2 v:
    big_step e1 h1 (succes v) h2 ->
    big_step (ETryCatch e1 e2) h1 (succes v) h2
  | TryCatch_error_big_step h1 h2 h3 e1 e2 v1 r:
    big_step e1 h1 (error v1) h2 ->
    big_step (EApp e2 (EVal v1)) h2 r h3->
    big_step (ETryCatch e1 e2) h1 r h3.

  Definition ELet x e1 e2  := (EApp (ELam x e2) e1).

Create HintDb my_hints.
Global Hint Constructors big_step : my_hints.
Global Hint Extern 0 (big_step (subst _ _ _) _ _ _ ) =>
   (simpl; rewrite ?String.eq_dec_eq, ?String.eq_dec_neq) : my_hints.
Definition test1_expr := (ETryCatch (EOp EqOp (EVal (VNat 10)) (EVal (VNat 10))) (ELam "e" (EOp EqOp (EVar "e") (EVal (VNat 2))))).
(*tests*)
Lemma test1:
  big_step test1_expr  NatMap.empty (succes (VBool true)) NatMap.empty .
Proof.
  eauto with my_hints.
Qed.

(* Lemma wp_test1: 
 wp test1_expr test1  Phi EPhi.
Proof. *)
Definition test2_expr :=(ETryCatch (EThrow (EVal (VNat 8))) (ELam "e" (EOp EqOp (EVar "e") (EVal (VNat 2))))).
Lemma test2:
  big_step  test2_expr NatMap.empty (succes (VBool false)) NatMap.empty.
Proof.
  apply (TryCatch_error_big_step _ NatMap.empty _ _ _ (VNat 8) _);eauto with my_hints.
Qed.

Definition test3_expr :=
 (ETryCatch (EOp AddOp (EVal (VNat 10)) (EThrow (EVal (VNat 8)))) (ELam "e" (EOp EqOp (EVar "e") (EVal (VNat 2))))).
Lemma test3:
  big_step  test3_expr NatMap.empty (succes (VBool false)) NatMap.empty.
Proof.
  apply (TryCatch_error_big_step _ NatMap.empty _ _ _ (VNat 8) _);eauto with my_hints.
Qed.

Definition test4_expr :=
(ETryCatch 
  (EOp AddOp (EThrow (EVal (VNat 8))) (EThrow (EVal (VNat 2))))
  (ELam "e" (EOp EqOp (EVar "e") (EVal (VNat 2))))
  ).
Lemma test4 : big_step  
   test4_expr NatMap.empty (succes (VBool true)) NatMap.empty.
  Proof.
    apply (TryCatch_error_big_step _ NatMap.empty _ _  _ (VNat 2) _  ); eauto with my_hints.
  Qed.

Definition test5_expr :=
(ETryCatch
    (EThrow (EThrow (EVal (VNat 2)))) 
  (ELam "e" (EOp EqOp (EVar "e") (EVal (VNat 2))))
  ).
Lemma test5 : big_step
   test5_expr NatMap.empty 
  (succes (VBool true)) NatMap.empty.
  Proof.
    eapply TryCatch_error_big_step; eauto with my_hints.
  Qed.
Definition h1 : expr := (ELam "e"  (EVal (VLam "x" (EVal (VBool true))))).
Definition h2 : expr := (ELam "e" (EOp EqOp (EVar "e") (EVal (VNat 3)))).
Definition x1 :expr := (EVal (VNat 8)).

Definition test6_expr :=
(ETryCatch 
    (EApp (ETryCatch (ESeq (EThrow (EVal (VNat 8 ))) (ELam "x" (EVar "x"))) h1) x1)
    h2).
Lemma test6 : big_step test6_expr
   NatMap.empty (succes (VBool true)) NatMap.empty.
Proof. eapply TryCatch_succes_big_step. eapply App_big_step; [eauto with my_hints | eapply TryCatch_error_big_step; simpl; eauto with my_hints | eauto with my_hints ]
  . 
Qed.

Definition test7_expr :=
(ETryCatch 
    (EApp (ETryCatch (ELam "x" (EThrow (EVar "x" ))) h1) x1)
    h2).
Lemma test7 : big_step test7_expr 
   NatMap.empty (succes (VBool false)) NatMap.empty.
Proof.  eapply TryCatch_error_big_step.
  - eapply App_big_step  ; eauto with my_hints.
  -unfold h2.
    +eauto with my_hints.
Qed.

Definition test8_expr :=
(ELet "l" (EAlloc (EVal (VNat 0))) 
  (ESeq (ETryCatch 
    (ESeq (EStore (EVar "l") (EVal (VNat 10))) (EThrow (EVal (VNat 8)))) (ELam "e" (EVar "e")) )
  (ELoad (EVar "l")))).
Lemma test8:
  big_step test8_expr
   NatMap.empty (succes (VNat 10)) (NatMap.singleton 0 (VNat 10)).
Proof.
  unfold ELet. eapply App_big_step.
  -eauto with my_hints.
  -eapply Lam_big_step.
  -simpl. eapply Seq_big_step. 
  + eapply TryCatch_error_big_step.
   *eapply Seq_big_step; eauto with my_hints. eapply Store_big_step.
    -- eauto with my_hints.
    -- eauto with my_hints.
    --map_solver.
    * eauto with my_hints.
  + eauto with my_hints.
Qed.

Definition test9_expr :=(ETryCatch (ETryCatch (EThrow (EVal (VNat 2))) (ELam "e" (EThrow (EOp AddOp (EVar "e") (EVal (VNat 3)))))) (ELam "e" (EVar "e")) ).
Lemma test9:
  big_step test9_expr NatMap.empty (succes (VNat 5)) NatMap.empty.
Proof.
  apply (TryCatch_error_big_step _ NatMap.empty _ _ _ (VNat 5) _);eauto with my_hints.
  eapply TryCatch_error_big_step;eauto with my_hints.
Qed.
  
Notation sepProp := (sepProp val).

Global Hint Extern 0 (disjoint _ _) =>
  apply disjoint_comm; assumption : core.

(*weakest pre condition and related rules*)

Definition wp (e : expr) (Phi EPhi: val -> sepProp)  : sepProp := fun h =>
  forall hf, disjoint h hf ->
    exists vret h',
      disjoint h' hf /\
      ((big_step e (union h hf) (succes vret) (union h' hf) /\
      Phi vret h') \/
      (big_step e (union h hf) (error vret) (union h' hf) /\
      EPhi vret h')).

(*wp rules for values and sequencing*)
Lemma Val_wp Phi EPhi v :
  Phi v |~ wp (EVal v) Phi EPhi.
Proof.
  unfold sepEntails, wp. intros h1 H h2.
  exists v. exists h1. split; [done|..]. left.
  econstructor;[..|done]. repeat econstructor.
Qed.

Lemma Seq_wp Phi EPhi e1 e2 :
  wp e1 (fun _ => wp e2 Phi EPhi) EPhi |~ wp (ESeq e1 e2) Phi EPhi.
Proof. unfold "|~", wp . intros h Hwp hf Hdisj. specialize Hwp with hf.
   apply Hwp in Hdisj as [vret' [h'' (H1 & [(H2 & H3)|(H2 & H3)] )]].
   -specialize H3 with hf;
   apply H3 in H1 as [vret [h' (Hx & [(Hy & Hz)|(Hy & Hz)])]];
    exists vret, h';repeat split; eauto using big_step.
  - exists vret', h'';repeat split; eauto using big_step.
Qed.

Lemma Seq_wp_error Phi EPhi v e2 :
   EPhi v |~ wp (ESeq (EThrow (EVal v)) e2) Phi EPhi.
Proof. unfold "|~", wp . intros h Hwp hf Hdisj.
  exists v, h. split; try done. right; split; try done. eauto using big_step.
Qed.
(*structural wp rules*)
Lemma wp_frame Phi EPhi R e :
  wp e Phi EPhi** R |~ wp e (fun vret => Phi vret ** R) (fun vret => EPhi vret ** R).
Proof.
  unfold wp.
  intros h (h1 & h2 & -> & Hdisj & Hwp & HR) hf' Hdisj'.
  (* remember Hdisj as Hdisj12. *)
  (* specialize Hwp with (union h1 h2) as Hwp2. *)
  assert (disjoint h1 (union h2 hf')).
  {apply disjoint_comm, disjoint_union.  apply disjoint_union in Hdisj' as [??]. by split. } 
  apply Hwp in H as (vret & h' & Hdisj1' & [(H1 & H2) | (H1 & H2)]);apply disjoint_union in  Hdisj' as [??];
apply disjoint_comm, disjoint_union in  Hdisj1' as [??];
exists  vret, (union h' h2); split; try done; try (apply disjoint_union; by split); [left | right];
replace (union (union h' h2 ) hf') with (union h' (union h2 hf')) by apply union_assoc; replace (union (union h1 h2) hf') with (union h1 (union h2 hf')) by apply union_assoc;
split;try done; by exists h', h2. 
Qed.

Lemma wp_mono Phi EPhi Psi EPsi e :
  (forall vret, Phi vret |~ Psi vret) ->
  (forall vret, EPhi vret |~ EPsi vret) ->
  wp e Phi EPhi |~ wp e Psi EPsi.
Proof. intros Hmono h Hwp hf h2 Hdisj.  
  unfold wp in * .
  destruct (hf h2 Hdisj) as (vret & h' & Hdisj' & Hstep).
  exists vret, h'.
  split; [apply Hdisj'| ].
  destruct Hstep as [[Hbig Hphi] | [Hbig Hephi]].
  - left. split; by try apply Hmono.
  - right. split; [done|]. by apply h.
Qed. 

(** The rules for binary operators. *)

Lemma Op_wp Phi EPhi op v1 v2 v :
  eval_bin_op op v1 v2 = Some v ->
  Phi v |~ wp (EOp op (EVal v1) (EVal v2)) Phi EPhi.
Proof.
  intros Hop h HPhi hf Hdisj. exists v, h. eauto using big_step.
Qed.

Lemma Op_wp_error1 Phi EPhi op v1 v2  :
  (* eval_bin_op op v1 v2 = Some v -> *)
  EPhi v1 |~ wp (EOp op (EThrow (EVal v1)) (EVal v2)) Phi EPhi.
Proof.
  intros h HPhi hf Hdisj. exists v1, h. split; try done. right; repeat split; try done. eauto using big_step.
Qed.
Lemma Op_wp_error2 Phi EPhi op  v2 e  :
  (* eval_bin_op op v1 v2 = Some v -> *)
  EPhi v2 |~ wp (EOp op  e (EThrow (EVal v2))) Phi EPhi.
Proof.
  intros h HPhi hf Hdisj. exists v2, h. split; try done. right; repeat split; try done. eauto using big_step.
Qed.



(*wp rules for errors*)
Lemma Throw_wp Phi EPhi e : (* Primitive rule *)
  wp e EPhi EPhi |~ wp (EThrow e) Phi EPhi.
Proof.
  unfold sepEntails, wp. intros h1 H1 h2 H2. apply H1 in H2 as (v&h3&H2&[(H3& H4) | (H3& H4)]);
  exists v; exists h3; split; try done;right; split; try done; [by apply Throw_big_step|by apply Throw_error_big_step].
Qed.

Lemma Throw_Val_wp Phi EPhi v : (* Can be derived from [Val_wp] and [Throw_wp] *)
  EPhi v |~ wp (EThrow (EVal v)) Phi EPhi.
Proof. eapply sepEntails_trans. 
  -eapply Val_wp.
  -eapply Throw_wp.
Qed. 

Lemma TryCatch_wp Phi EPhi e1 e2 :
  wp e1 Phi (fun w => wp (EApp e2 (EVal w)) Phi EPhi)
  |~ wp (ETryCatch e1 e2) Phi EPhi.
Proof.
  unfold sepEntails, wp. intros h1 H1 h2 H2. apply H1 in H2 as (v&h3&H2&[(H3& H4) | (H3& H4)]).
  - exists v; exists h3; split; [done|].
    left. split; by try apply TryCatch_succes_big_step.
  - apply H4 in H2 as (v2&h4&H5&[(H6& H7) | (H6& H7)]);
    exists v2;exists h4;split;try done;[left|right]; split;
    by try eapply TryCatch_error_big_step.
Qed.

(*wp rules for lambdas and aplications*)
Lemma App_wp Phi EPhi x e v :
  wp (subst x v e) Phi EPhi |~ wp (EApp (EVal (VLam x e)) (EVal v)) Phi EPhi.
Proof. unfold wp. intros h H hf Hdisj. specialize H with hf as Hhf.
   apply Hhf in Hdisj as (vret & h' & Hdisjf & [(Hbig & HPhi)|(Hbig & HPhi)]);
   exists vret, h'; info_eauto using big_step.
Qed. 

Lemma App_wp_error Phi EPhi  e v :
  EPhi v |~ wp (EApp e (EThrow (EVal v))) Phi EPhi.
Proof.
  unfold wp. intros h1 H1 h2 H2.  exists v, h1. split; try done. right.   eauto with my_hints.
Qed.  

Lemma Lam_wp Phi EPhi x e :
  Phi (VLam x e) |~ wp (ELam x e) Phi EPhi.
Proof. 
  unfold wp. intros h HPi hf Hdisj. exists (VLam x e), h. info_eauto using big_step.
Qed.

Lemma AppRec_wp Phi EPhi f x e v :
  wp (subst x v (subst f (VRec f x e) e)) Phi EPhi
  |~ wp (EApp (EVal (VRec f x e)) (EVal v)) Phi EPhi.
Proof.
  unfold wp. intros h1 H1 h2 H2.
  apply H1 in H2 as (vret & h' & H2 & [(H3&H4)|(H3&H4)]);eexists; exists h';split;try done
  ;eauto with my_hints. 
Qed.

Lemma AppRec_wp_error Phi EPhi f x e v :
  EPhi v |~ wp (EApp (EVal (VRec f x e)) (EThrow (EVal v))) Phi EPhi.
Proof.
  intros h H hf Hdisj.
  exists v, h. split; 
  eauto with my_hints.
Qed.

Lemma Rec_wp Phi EPhi f x e :
  Phi (VRec f x e) |~ wp (ERec f x e) Phi EPhi.
Proof.
   unfold wp. intros h1 H1 h2 H2. eexists. exists h1. eauto with my_hints.  
Qed.

(*wp rules for pairs*)
Lemma Pair_wp Phi EPhi v1 v2 :
  Phi (VPair v1 v2) |~ wp (EPair (EVal v1) (EVal v2)) Phi EPhi.
Proof.
  unfold wp. intros h1 H1 h2 H2. eexists. exists h1. eauto with my_hints.
Qed.  

Lemma Pair_wp_error1 Phi EPhi v1 v2 :
  EPhi v1 |~ wp (EPair (EThrow (EVal v1)) (EVal v2)) Phi EPhi.
Proof. 
  unfold wp. intros h1 H1 h2 H2.  exists v1, h1. split; try done. right.   eauto with my_hints.
Qed.
Lemma Pair_wp_error2 Phi EPhi e  v2 :
  EPhi v2 |~ wp (EPair e (EThrow (EVal v2))) Phi EPhi.
Proof. 
  unfold wp. intros h1 H1 h2 H2.  exists v2, h1. split; try done. right.   eauto with my_hints.
Qed.

Lemma Fst_wp Phi EPhi v1 v2 :
  Phi v1 |~ wp (EFst (EVal (VPair v1 v2))) Phi EPhi.
Proof. 
  unfold wp. intros h1 H1 h2 H2. eexists. exists h1. eauto with my_hints.
Qed. 

Lemma Fst_wp_error Phi EPhi v:
  EPhi v |~ wp (EFst (EThrow (EVal v))) Phi EPhi.
Proof.
  unfold wp. intros h1 H1 h2 H2.  exists v, h1. split; try done. right.   eauto with my_hints.
Qed. 


Lemma Snd_wp Phi EPhi v1 v2 :
  Phi v2 |~ wp (ESnd (EVal (VPair v1 v2))) Phi EPhi.
Proof. 
  unfold wp. intros h1 H1 h2 H2. eexists. exists h1. eauto with my_hints.
Qed. 

Lemma Snd_wp_error Phi EPhi v:
  EPhi v |~ wp (ESnd (EThrow (EVal v))) Phi EPhi.
Proof.
  unfold wp. intros h1 H1 h2 H2.  exists v, h1. split; try done. right.   eauto with my_hints.
Qed. 
(*wp rules for if*)
Lemma If_true_wp Phi EPhi e2 e3 :
  wp e2 Phi EPhi |~ wp (EIf (EVal (VBool true)) e2 e3) Phi EPhi.
Proof.
 unfold wp. intros h1 H1 h2 H2.
 apply H1 in H2 as (vret & h' & H2 & [(H3 & H4)|(H3& H4)]);
 exists vret; exists h'; split; eauto with my_hints. 
Qed.

Lemma If_false_wp Phi EPhi e2 e3 :
  wp e3 Phi EPhi |~ wp (EIf (EVal (VBool false)) e2 e3) Phi EPhi.
Proof.  unfold wp. intros h1 H1 h2 H2.
 apply H1 in H2 as (vret & h' & H2 & [(H3 & H4)|(H3& H4)]);
 exists vret; exists h'; split; eauto with my_hints.
Qed. 

Lemma If_throw_wp Phi EPhi v e2 e3 :
   EPhi v
  |~ wp (EIf (EThrow (EVal v)) e2 e3) Phi EPhi.
Proof.
  intros h1 H1 h2 H2.
  exists v, h1; split; [apply H2 | right]; split; [|done].
  eapply If_error_big_step, Throw_big_step, Val_big_step.
Qed.


(*wp rules for heap operations*)
Lemma Store_wp l v w :
  l ~> v |~ wp (EStore (EVal (VLoc l)) (EVal w))
               (fun vret => @[ vret = VLoc l ] ** l ~> w)
               (fun vret => @[ vret = VLoc l ] ** l ~> w).
Proof.
  intros h Hl hf Hdisj.
  unfold points_to in Hl; subst h.
  apply disjoint_singleton in Hdisj.
  exists (VLoc l), (singleton l w). split.
  - by apply disjoint_singleton.
  -left.
  split.
  { 
    replace (union (singleton l w) hf) with
      (insert l w (union (singleton l v) hf)) by map_solver.
    eapply Store_big_step; [eapply Val_big_step..|].
    by rewrite lookup_union, lookup_singleton, Nat.eq_dec_eq. } unfold sepPure.
  exists NatMap.empty, (singleton l w).
  split; [map_solver|].
  split; [apply NatMap.disjoint_empty|].
  by split.
Qed.

Lemma store_throw_r_wp Phi EPhi v e:
  EPhi v
  |~ wp (EStore e (EThrow (EVal v))) Phi EPhi.
Proof.
  unfold wp, sepEntails.
  intros h1 H h2 Hdisj.
  exists v,h1. split; 
  eauto with my_hints.
Qed.

Lemma store_throw_l_wp Phi EPhi v1 v2:
  EPhi v1
  |~ wp (EStore (EThrow (EVal v1)) (EVal v2)) Phi EPhi.
Proof.
  unfold wp, sepEntails.
  intros h1 H h2 Hdisj.
  exists v1,h1. split; 
  eauto with my_hints.
Qed.

Lemma Load_wp l v :
  l ~> v |~ wp (ELoad (EVal (VLoc l))) (fun vret => @[ vret = v ] ** l ~> v) (fun vret => @[ vret = v ] ** l ~> v) .
Proof. unfold wp. intros h Hlv  hf Hdisj.
 exists v, h. split; [apply Hdisj|]. left. split.
- eapply (Load_big_step ).
 + apply Val_big_step.
 + unfold "~>"  in Hlv. rewrite Hlv in *. map_solver.  
- unfold sepPure. exists NatMap.empty, h. repeat split; try map_solver;try apply disjoint_empty; done . 
Qed. 

Lemma load_throw_wp Phi EPhi v :
  EPhi v
  |~ wp (ELoad (EThrow (EVal v))) Phi EPhi.
Proof.
  unfold wp, sepEntails.
  intros h1 H h2 Hdisj.
  exists v,h1. split; 
  eauto with my_hints.
Qed.

Lemma Alloc_wp v :
  EMP |~ wp (EAlloc (EVal v)) (fun vret => Ex l, @[ vret = VLoc l ] ** l ~> v)  
  (fun vret => Ex l, @[ vret = VLoc l ] ** l ~> v) .
  
  (* EPhi. *)
Proof. unfold "EMP". intros h -> hf Hdisj. exists (VLoc (fresh hf)), (singleton (fresh hf) v).
  split.
  - apply disjoint_singleton, lookup_fresh.
  - left. split.
    + rewrite union_empty_l. replace (union (singleton (fresh hf) v) hf) with (insert (fresh hf) v hf) by map_solver. eapply Alloc_big_step. constructor. 
    + exists (fresh hf). unfold sepPure, sepSep. exists empty, (singleton (fresh hf) v) . repeat split. apply disjoint_empty. 
Qed. 

Lemma alloc_throw_wp Phi EPhi v :
  EPhi v
  |~ wp (EAlloc (EThrow (EVal v))) Phi EPhi.
Proof.
   unfold wp, sepEntails.
  intros h1 H h2 Hdisj.
  exists v,h1. split; 
  eauto with my_hints.
Qed.

Lemma Free_wp l v :
  l ~> v |~ wp (EFree (EVal (VLoc l))) (fun vret => @[ vret = v ]) (fun vret => @[ vret = v ]).
Proof. intros h -> hf Hdisj. exists v, empty; repeat split.
  -apply disjoint_empty.
  - rewrite union_empty_l.
  assert (delete l hf = hf). 
  {unfold disjoint in Hdisj. specialize Hdisj with l. destruct Hdisj as [H1| H2]; simpl. - rewrite  (lookup_singleton l l) in H1. destruct (Nat.eq_dec l l); try done.
  - map_solver.  }
   replace hf with (delete l (insert l v hf) )by (rewrite delete_insert; destruct (Nat.eq_dec l l); by simpl).
   left. split; try done. eapply (Free_big_step _ _ (EVal (VLoc l)) _ _) ; try map_solver. replace  (union (singleton l v) (delete l (insert l v hf))) with (insert l v hf) by map_solver. eauto using big_step.
Qed.

Lemma free_throw_wp Phi EPhi v :
  EPhi v
  |~ wp (EFree (EThrow (EVal v))) Phi EPhi.
Proof.
   unfold wp, sepEntails.
  intros h1 H h2 Hdisj.
  exists v,h1. split; 
  eauto with my_hints.
Qed.

(*context definitions and rules*)
Inductive ctx : (expr -> expr) -> Prop :=
  | App_r_ctx e : ctx (EApp e)
  | App_l_ctx v : ctx (fun x => EApp x (EVal v))
  | Op_r_ctx op e : ctx (EOp op e)
  | Op_l_ctx op v : ctx (fun x => EOp op x (EVal v))
  | Pair_l_ctx e : ctx (EPair e)
  | Pair_r_ctx v : ctx (fun x => EPair x (EVal v))
  | Fst_ctx : ctx EFst
  | Snd_ctx : ctx ESnd
  | If_ctx e2 e3 : ctx (fun x => EIf x e2 e3)
  | Seq_ctx e : ctx (fun x => ESeq x e)
  | Alloc_ctx : ctx EAlloc
  | Load_ctx : ctx ELoad
  | Store_ctx_r e : ctx (EStore e)
  | Store_ctx_l v : ctx (fun x => EStore x (EVal v))
  | Free_ctx : ctx EFree
  (* you can evaluate under a throw *)
  | Throw_ctx : ctx EThrow 
  (* you can evaluate the error handler  *)
  (* | TryCatch_r_ctx e : ctx (ETryCatch e) *)
  (* you can evaluate under an error handler *)
  (* | TryCatch_l_ctx v : ctx ( fun x => ETryCatch x (EVal v)) *)
  | Id_ctx : ctx (fun x => x)
  | Compose_ctx k1 k2 : ctx k1 -> ctx k2 -> ctx (fun x => k1 (k2 x)).

(** To carry out our proofs, we define the [inv_big] tactic. This tactic is
similar to the one we have seen in week 5, but extended for the new constructs
of our language. The tactic can be used to repeatedly perform inversion on
[big_step] hypotheses where the first argument is a constructor. *)

Ltac inv_big :=
  repeat match goal with
  | _ => progress simplify_eq
  | H : big_step (EVal _) _ _ _ |- _ => inv H
  | H : big_step (ELam _ _) _ _ _ |- _ => inv H
  | H : big_step (ERec _ _ _) _ _ _ |- _ => inv H
  | H : big_step (EApp _ _) _ _ _ |- _ => inv H
  | H : big_step (EOp _ _ _) _ _ _ |- _ => inv H
  | H : big_step (EPair _ _) _ _ _ |- _ => inv H
  | H : big_step (EFst _) _ _ _ |- _ => inv H
  | H : big_step (ESnd _) _ _ _ |- _ => inv H
  | H : big_step (EIf _ _ _) _ _ _ |- _ => inv H
  | H : big_step (ESeq _ _) _ _ _ |- _ => inv H
  | H : big_step (EAlloc _) _ _ _ |- _ => inv H
  | H : big_step (ELoad _) _ _ _ |- _ => inv H
  | H : big_step (EStore _ _) _ _ _ |- _ => inv H
  | H : big_step (EFree _) _ _ _ |- _ => inv H
  | H : big_step (EThrow _) _ _ _ |- _ => inv H
  | H : big_step (ETryCatch _ _) _ _ _ |- _ => inv H
  end.
 
Lemma big_step_ctx k e r3  h1 h3 :
  ctx k ->
  big_step (k e) h1 r3 h3 <->
  (exists v2 h2,
  big_step e h1 (succes v2) h2 /\
  big_step (k (EVal v2)) h2 r3 h3)
  \/  (exists v2 h2,
  (big_step e h1 (error v2) h2 /\
  big_step (k (EThrow (EVal v2))) h2 r3 h3))
  . Proof.
    intros Hk. revert e r3 h1 h3.
  induction Hk; intros e' v3 h1 h3;
    (split; [intros ?|intros [(?&?&?&?)|(?&?&?&?)] ]);  inv_big;
     try(left; eexists _,_;  eauto using big_step; done);
     try(right; eexists _,_;  eauto using big_step; done);
    eauto using big_step .
   -destruct v3; [right | left];eauto using big_step.
   - apply IHHk1 in H as [(?&?&?&?)| (?&?&?&?)].
     + apply IHHk2 in H as [(?&?&?&?)|(?&?&?&?)];
      [left| right]; exists x2,x3; split; try done; apply IHHk1; left; exists x, x0; split; try done.
     + apply IHHk2 in H as [(?&?&?&?)|(?&?&?&?)];
      [left| right]; exists x2,x3; split; try done; apply IHHk1; right; exists x, x0; split; try done.
  - apply IHHk1 in H0 as [(?&?&?&?)|(?&?&?&?)].
    +apply IHHk1. left; exists x2, x3;split;try done; apply IHHk2; left; exists x, x0. by split.
    +apply IHHk1. right; exists x2, x3;split;try done ;  apply IHHk2. left; exists x, x0. split; try done.
  - apply IHHk1 in H0 as [(?&?&?&?)|(?&?&?&?)].
    +apply IHHk1. left; exists x2, x3;split;try done; apply IHHk2; right; exists x, x0. by split.
    +apply IHHk1. right; exists x2, x3;split;try done ;  apply IHHk2. right; exists x, x0. split; try done.
  Qed.

(* Lemma wp_ctx Phi EPhi k e :
  ctx k ->
  wp e (fun vret => wp (k (EVal vret)) Phi EPhi) EPhi |~ wp (k e) Phi EPhi.
Proof. 
intros Hk h Hwp hf Hdisj.
destruct (Hwp hf Hdisj) as (v2 & h2 & Hdisj2 & [(?&?)|(?&?)]). 

-  destruct (H0 hf Hdisj2) as (v3 & h3 & Hdisj3 & [(?&?) | (?&?)]).
 + exists v3, h3. split; try done. left. split; try done.    apply big_step_ctx; try done. left.  
  exists v2, (union h2 hf). split; try done.
 + exists v3, h3. split; try done. right. split; try done.    apply big_step_ctx; try done. left.  
  exists v2, (union h2 hf). split; try done.
-  


 destruct (Hwp hf Hdisj) as (v3 & h3 & Hdisj3 & [(?&?) | (?&?)]). exists v3, h3; split; try done; [left|right]. split; try done.    apply big_step_ctx; try done; right;  
exists v2, h2. split;try done. right ; by split.


destruct (H0 hf Hdisj2) as (v3 & h3 & Hdisj3 & [(?&?) | (?&?)]); exists v3, h3; split; try done; [left|right]; split; try done;    apply big_step_ctx; try done; right;  
  exists v2, (union h2 hf); split; try done.
Qed. *)

Lemma wp_ctx Phi EPhi k e :
  ctx k ->
  wp e (fun vret => wp (k (EVal vret)) Phi EPhi) (fun vret => wp (k (EThrow (EVal vret))) Phi EPhi) |~ wp (k e) Phi EPhi.
Proof. 
intros Hk h Hwp hf Hdisj.
destruct (Hwp hf Hdisj) as (v2 & h2 & Hdisj2 & [(?&?)|(?&?)]). 

-  destruct (H0 hf Hdisj2) as (v3 & h3 & Hdisj3 & [(?&?) | (?&?)]).
 + exists v3, h3. split; try done. left. split; try done.    apply big_step_ctx; try done. left.  
  exists v2, (union h2 hf). split; try done.
 + exists v3, h3. split; try done. right. split; try done.    apply big_step_ctx; try done. left.  
  exists v2, (union h2 hf). split; try done.
-  destruct (H0 hf Hdisj2) as (v3 & h3 & Hdisj3 & [(?&?) | (?&?)]); exists v3, h3; split; try done; [left|right]; split; try done;    apply big_step_ctx; try done; right;  
  exists v2, (union h2 hf); split; try done.
Qed.
(*sepentails with diffrent order and let rules*)
  
Lemma sepEntails_trans' (P Q R : sepProp) :
  (Q |~ R) -> (P |~ Q) -> P |~ R.
Proof. intros. by eapply sepEntails_trans. Qed.

  (*dumb data base that provides no guarantees*)
Create HintDb wp_hints.

(* Basis waarde- en structurele regels *)
Global Hint Resolve Val_wp : wp_hints.
Global Hint Resolve Lam_wp : wp_hints.
Global Hint Resolve Rec_wp : wp_hints.
Global Hint Resolve Seq_wp : wp_hints.

(* Binaire operatoren *)
Global Hint Resolve Op_wp : wp_hints.
Global Hint Resolve Op_wp_error1 : wp_hints.
Global Hint Resolve Op_wp_error2 : wp_hints.

(* Control flow *)
Global Hint Resolve If_true_wp : wp_hints.
Global Hint Resolve If_false_wp : wp_hints.
Global Hint Resolve If_throw_wp : wp_hints.

(* Exception handling *)
Global Hint Resolve Throw_wp : wp_hints.
Global Hint Resolve Throw_Val_wp : wp_hints.
Global Hint Resolve TryCatch_wp : wp_hints.

(* Function applicatie *)
Global Hint Resolve App_wp : wp_hints.
Global Hint Resolve AppRec_wp : wp_hints.

 (* Pairs *)
Global Hint Resolve Pair_wp : wp_hints.
Global Hint Resolve Fst_wp : wp_hints.
Global Hint Resolve Snd_wp : wp_hints.

(* Heap operaties *)
Global Hint Resolve Alloc_wp : wp_hints.
Global Hint Resolve Load_wp : wp_hints.
Global Hint Resolve Store_wp : wp_hints.
Global Hint Resolve Free_wp : wp_hints.

(* Error propagatie voor heap ops *)
Global Hint Resolve alloc_throw_wp : wp_hints.
Global Hint Resolve load_throw_wp : wp_hints.
Global Hint Resolve store_throw_l_wp : wp_hints.
Global Hint Resolve store_throw_r_wp : wp_hints.
Global Hint Resolve free_throw_wp : wp_hints.
Global Hint Resolve Pair_wp_error1: wp_hints.
Global Hint Resolve Pair_wp_error2: wp_hints.
Global Hint Resolve Fst_wp_error: wp_hints.
Global Hint Resolve Snd_wp_error: wp_hints.
Global Hint Resolve App_wp_error: wp_hints.
Global Hint Resolve AppRec_wp_error: wp_hints.

(* Context regel *)
Global Hint Resolve wp_ctx : wp_hints.

Ltac solve_wp := eauto with wp_hints.

Ltac solve_sepEntails := eapply sepEntails_trans'; solve_wp.

  
Lemma Let_wp Phi EPhi x e1 e2 :
  wp e1 (fun vret => wp (subst x vret e2) Phi EPhi) (fun vret => wp ( (EThrow (EVal vret))) Phi EPhi) |~ wp (ELet x e1 e2) Phi EPhi.
Proof.
   unfold ELet. eapply sepEntails_trans'. 
  - apply (wp_ctx Phi EPhi (fun e => EApp (ELam x e2) e)). apply App_r_ctx.
  - apply wp_mono; intros vret.
    +eapply sepEntails_trans'.
      * apply (wp_ctx Phi EPhi (fun e => EApp e (EVal vret)) (ELam x e2)). apply App_l_ctx.
      * solve_sepEntails.
    + apply (sepEntails_trans' _ (wp (EThrow (EVal vret)) 
    (fun v0 => wp (EApp (ELam x e2) (EVal v0)) Phi EPhi) 
    (fun v0 => wp (EApp (ELam x e2) (EThrow (EVal v0))) Phi EPhi))).
      * apply (wp_ctx Phi EPhi (fun e => EApp (ELam x e2) e) (EThrow (EVal vret))). apply App_r_ctx.
      * intros h H1. unfold wp in *. intros h2 Hdisj.
        destruct (H1 h2 Hdisj) as (vret' & h' & Hdisj' & Hstep).
        exists vret', h'. split; [exact Hdisj' |].
        inversion Hstep as [[Hbig Hphi] | [Hbig Hephi]].
        -- inversion Hbig.
(* Admitted. *)
        -- right. split; [done|]. intros hf Hdisj_hf.
           exists vret', h'.
           split; [done|].
           right. split; [| done].
           eauto with my_hints.
Qed.

(* Let binding *)
Global Hint Resolve Let_wp : wp_hints.



(*tests of wp*)
Definition Phi1 : val -> sepProp := (fun _ => EMP).
Definition EPhi1 : val -> sepProp := (fun _ => EMP).
Definition Phi8 : val -> sepProp :=  (fun _ => Ex l, l ~> (VNat 10)).
Definition EPhi8 : val -> sepProp := (fun _ => Ex l, l ~> (VNat 10)).

Lemma test1wp:
EMP |~ wp test1_expr Phi1 EPhi1.
Proof.
  unfold test1_expr. solve_sepEntails. eapply sepEntails_trans'. 
    + by eapply Op_wp.
    + simpl. unfold Phi1. eapply sepEntails_refl.
Qed.

Lemma test2wp:
EMP |~ wp test2_expr Phi1 EPhi1.
Proof.
  unfold test2_expr, Phi1, EPhi1. solve_sepEntails. solve_sepEntails.
    eapply sepEntails_trans'.
      + eapply  (wp_ctx _ _ (fun s => EApp s (EVal (VNat 8 )) )) ; constructor.
      + solve_sepEntails.  solve_sepEntails. 
        eapply sepEntails_trans'; [eapply Op_wp|].
        ++done.
        ++eapply sepEntails_refl.
Qed.

Lemma test3wp:
EMP |~ wp test3_expr Phi1 EPhi1.
Proof.
  solve_sepEntails.
  eapply  sepEntails_trans'. 
  - eapply wp_ctx ; constructor. 
  - solve_sepEntails. solve_sepEntails.
    eapply sepEntails_trans'; [eapply  (wp_ctx _ _ (fun s => EApp s (EVal (VNat 8 )) )) ; constructor|].
    solve_sepEntails. solve_sepEntails.
       eapply sepEntails_trans'; [eapply Op_wp|];
       [done| eapply sepEntails_refl].
Qed.
(* Lemma test8wp:  
EMP |~ wp test8_expr Phi8 EPhi8.
Proof.
  unfold test8_expr, Phi8, EPhi8 .
  eapply sepEntails_trans'. 
  -apply Let_wp.
  -apply Alloc_wp.

  (* unfold ELet.  *)
  solve_sepEntails. simpl. solve_sepEntails. eapply wp_mono.
  - intros vret. apply sepExist_elim; intros l.
    apply sepPure_elim; intros ->.
    solve_sepEntails. solve_sepEntails. solve_sepEntails.
    eapply sepEntails_trans;[eapply (Store_wp l (VNat 0) (VNat 10) EPhi8)|].
    eapply wp_mono.
    +intros vret. apply sepPure_elim.  intros ->.
     solve_sepEntails.
     eapply sepEntails_trans'; [apply (wp_ctx _ _ (fun x => EApp x (EVal (VNat 8))) ); constructor|].
     solve_sepEntails. solve_sepEntails. simpl. solve_sepEntails.
     eapply sepEntails_trans; [eapply Load_wp|].
     eapply wp_mono; intros vret; apply sepPure_elim; intros ->; eapply sepExist_intro_alt; eapply sepEntails_refl.
    +intros vret.  
     (* eapply sepEntails_trans'; [eapply Throw_Val_wp|]. *)
     eapply sepEntails_trans'; [apply (wp_ctx _ _ (fun x => EApp x (EVal (vret))) ); constructor|].
     solve_sepEntails. solve_sepEntails. simpl. solve_sepEntails. unfold EPhi8.
     eapply sepEntails_trans'.
     *
     
     ; [eapply Load_wp|]. *apply sepPure_elim; intros ->. eapply wp_mono. (Load_wp l (VNat 10)).
     eapply wp_mono; intros vret'; apply sepPure_elim; intros ->; eapply sepExist_intro_alt; eapply sepEntails_refl.
  -intros vret. eapply sepEntails_trans'; [eapply Throw_Val_wp|].


   
   
   
 
   +eapply Seq_wp.
  + eapply Alloc_wp. [eapply Alloc_wp|]. simpl.
  
  - simpl. eapply sepEntails_trans'.
   +  eapply Alloc_wp. eapply wp_ctx. constructor.
   +
  - eapply sepEntails_trans'.
   +eapply Alloc_wp .
    apply Let_wp. e  apply Alloc_wp.
 *)

(*tests of if*)
Lemma test_If_throw_true_wp Phi EPhi v e :
  EPhi v
  |~ wp (EIf (EVal (VBool true)) (EThrow (EVal v)) e) Phi EPhi.
Proof.
  solve_sepEntails.
Qed.

Lemma test_If_throw_false_wp Phi EPhi v e :
  EPhi v
  |~ wp (EIf (EVal (VBool false)) e (EThrow (EVal v))) Phi EPhi.
Proof.
  solve_sepEntails.
Qed.




Lemma iftest:
EMP |~ wp (EIf (EThrow (EVal (VNat 8))) (EVal (VNat 1)) (EVal (VNat 1))) Phi1 EPhi1.
Proof.
  unfold Phi1, EPhi1. solve_sepEntails. eapply sepEntails_refl.
Qed.




(*tests of pairs and similair*)
Lemma wptest_pair_error1 :
  EMP |~ wp (EPair (EThrow (EVal (VNat 8))) (EVal (VNat 8))) Phi1 EPhi1.
Proof.
  solve_sepEntails. apply sepEntails_refl.
Qed.

Lemma wptest_pair_error2 :
  EMP |~ wp (EPair (EVal (VNat 8)) (EThrow (EVal (VNat 8)))) Phi1 EPhi1.
Proof.
  solve_sepEntails. apply sepEntails_refl.
Qed.

Lemma wptest_fst_error :
  EMP |~ wp (EFst (EThrow (EVal (VNat 8)))) Phi1 EPhi1.
Proof.
  solve_sepEntails. apply sepEntails_refl.
Qed.

Lemma wptest_snd_error :
  EMP |~ wp (ESnd (EThrow (EVal (VNat 8)))) Phi1 EPhi1.
Proof.
  solve_sepEntails. apply sepEntails_refl.
Qed.

Lemma nested_error_test : 
  EMP |~ wp (EFst (EPair (EThrow (EVal (VNat 8))) (EVal (VNat 8)))) Phi1 EPhi1.
Proof.
  eapply sepEntails_trans';[eapply wp_ctx; constructor|]. 
  solve_sepEntails. solve_sepEntails. apply sepEntails_refl.
Qed.

Definition EPhitest : val -> sepProp := (fun _ => Ex l, l ~> (VNat 0)).
(*tests of heap opperations*)
Lemma testAllocwp:
EMP |~wp (EAlloc (EVal (VNat  10))) Phi8 EPhi8.
Proof. 
  solve_sepEntails.
  eapply wp_mono;  intros vret;  eapply sepExist_elim; intros x; eapply sepPure_elim; intros;  intros h H0; by exists x.  
Qed.
Lemma testAllocfailwp:
EMP |~wp (ESeq (EThrow (EVal (VNat 8))) (EAlloc (EVal (VNat 10)))) Phi1 EPhi1.
Proof.
  eapply sepEntails_trans';[eapply Seq_wp_error| eapply sepEntails_refl ].
Qed.
Lemma teststore v1 v2 Phi EPhi : EPhi v1
  |~ wp (EStore (EThrow (EVal v1)) (EVal v2)) Phi EPhi.
Proof.
  solve_wp.
Qed.

(*tests of rec and apprec*)

Definition simple_rec :=
  ERec "fact" "n"
    (EIf (EOp EqOp (EVar "n") (EVal (VNat 0)))
        (EVal (VNat 1))
        (EOp MulOp (EVar "n") (EApp (EVar "fact") (EOp SubOp (EVar "n") (EVal (VNat 1)))))).

Definition Phi_simple : val -> sepProp := fun _ => EMP.
Definition EPhi_simple : val -> sepProp := fun _ => EMP.

Lemma test_Rec_wp_success :
  EMP |~ wp simple_rec Phi_simple EPhi_simple.
Proof.
   solve_sepEntails. apply sepEntails_refl.
Qed.

Definition rec_with_throw_arg :=
  EApp 
    (EVal (VRec "f" "x" (EVal (VNat 42))))  (* Recursieve functie-definitie *)
    (EThrow (EVal (VNat 99))).             (* Fout in het argument! *)

Definition EPhi_throw : val -> sepProp := fun v => @[ v = VNat 99 ].
Definition Phi_throw : val -> sepProp := fun _ => EMP.

Lemma test_AppRec_error_arg :
  EMP |~ wp rec_with_throw_arg Phi_throw EPhi_throw.
Proof.
  unfold rec_with_throw_arg, Phi_throw, EPhi_throw.
  solve_sepEntails.         
  eapply sepEntails_trans'.
  - apply (sepPure_intro (VNat 99 = VNat 99)).
    reflexivity.
  - apply sepEntails_refl.
Qed.
    (*stuff for extension we did not finish*)


Definition hoare (P : sepProp) (e : expr) (Phi EPhi : val -> sepProp) : Prop :=
  P |~ wp e Phi EPhi.

(* we are looking for an element in right nested pairs, "vipl" ((value,index), pair list) is here ((val to find,index nat),(head, next pair))
 where the pairs are nested like (a,(b,(c,d))) where a,b,c are values and d is the identity lambda it returns the index if it is found else error*)
 (*sub programs for processign the argument*)
 Definition value := EFst (EFst (EVar "vipl")).
 Definition index := ESnd (EFst (EVar "vipl")).
 Definition head := EFst (ESnd (EVar "vipl")).
 Definition tail := ESnd (ESnd (EVar "vipl")).
 Definition final := EVal (VNat 0).
(*sub programs*)
 Definition is_end := EOp EqOp final head.
 Definition is_found := EOp EqOp value head.
 Definition rec_case := EApp (EVar "Find") (EPair (EPair value (EOp AddOp index (EVal (VNat 1)))) tail).
 Definition not_error := (EIf is_found
                           index (*return index if value is found*)
                           rec_case (*go to recursive case other wise*)
                         ).
 (*program*)
 Definition Find := ERec "Find" "vipl" 
    (EIf is_end 
      (EThrow value) (*throw error when at end of list*)
      not_error
    ).
(*wrapper*)
Definition Find_Safe :=
  ELam "v" (
    ELam "list" (
      ETryCatch 
        (EApp Find (EPair (EPair (EVar "v") (EVal (VNat 1))) (EVar "list")))
        (ELam "w" (EVal (VNat (0))))
    )
  ).

(*test values*)
Definition my_list :=
  EPair
    (EVal (VNat 4))
    (EPair
        (EVal (VNat 9))
        (EPair (EVal (VNat 0)) (EVal (VNat 0)))).

Definition program :=
  EApp
    (EApp Find_Safe (EVal (VNat 9)))
    my_list.

Lemma test_program :
  big_step program NatMap.empty (succes (VNat 2)) NatMap.empty.
Proof.
  unfold program, Find_Safe, my_list.
  eapply App_big_step.
  - eauto with my_hints.
  - eauto with my_hints.
  - simpl. eapply TryCatch_succes_big_step, AppRec_big_step.
    + eauto with my_hints.
    + eauto with my_hints.
    + simpl. eapply If_big_step_false.
      * eauto with my_hints.
      * eapply If_big_step_false. 
        -- eapply Op_big_step;eauto with my_hints.
        -- eapply AppRec_big_step.
           ++ eapply Pair_big_step.
              ** eauto with my_hints.
              ** eapply Pair_big_step.
                 --- eapply Op_big_step.
                     +++ eauto with my_hints.
                     +++ eauto with my_hints.
                     +++ simpl. eauto with my_hints.
                 --- eauto with my_hints. 
           ++ eauto with my_hints.
           ++ simpl. eapply If_big_step_false.
              ** eapply Op_big_step. 
                 --- eauto with my_hints.
                 --- eauto with my_hints.
                 --- simpl. eauto with my_hints.   
              ** eapply If_big_step_true.
                 --- eapply Op_big_step. 
                     +++ eauto with my_hints.
                     +++ eauto with my_hints.
                     +++ simpl. eauto with my_hints.
                 --- eauto with my_hints.
Qed. 


Lemma wptest_pair_error1 :
  EMP |~ wp (EPair (EThrow (EVal (VNat 8))) (EVal (VNat 8))) Phi1 EPhi1.
Proof.
  unfold Phi1, EPhi1. eapply sepEntails_trans';[eapply Pair_wp_error1|]. 
  apply sepEntails_refl.
Qed.

Lemma wptest_pair_error2 :
  EMP |~ wp (EPair (EVal (VNat 8)) (EThrow (EVal (VNat 8)))) Phi1 EPhi1.
Proof.
  unfold Phi1, EPhi1. eapply sepEntails_trans';[eapply Pair_wp_error2|]. 
  apply sepEntails_refl.
Qed.

Lemma wptest_fst_error :
  EMP |~ wp (EFst (EThrow (EVal (VNat 8)))) Phi1 EPhi1.
Proof.
  unfold Phi1, EPhi1. eapply sepEntails_trans';[eapply Fst_wp_error|]. 
  apply sepEntails_refl.
Qed.

Lemma wptest_snd_error :
  EMP |~ wp (ESnd (EThrow (EVal (VNat 8)))) Phi1 EPhi1.
Proof.
  unfold Phi1, EPhi1. eapply sepEntails_trans';[eapply Snd_wp_error|]. 
  apply sepEntails_refl.
Qed.

Lemma nested_error_test : 
  EMP |~ wp (EFst (EPair (EThrow (EVal (VNat 8))) (EVal (VNat 8)))) Phi1 EPhi1.
Proof.
  unfold Phi1, EPhi1. 
  eapply sepEntails_trans';[eapply wp_ctx; constructor|]. 
  eapply sepEntails_trans';[eapply Pair_wp_error1|].
  eapply sepEntails_trans';[eapply Fst_wp_error|].
  apply sepEntails_refl.
Qed.

Lemma test3wp:
EMP |~ wp test3_expr Phi1 EPhi1.
Proof.
unfold test3_expr, Phi1, EPhi1. eapply sepEntails_trans'. -eapply TryCatch_wp.
- eapply  sepEntails_trans'. + eapply wp_ctx ; constructor. 
  + eapply sepEntails_trans'; [eapply Throw_Val_wp|].
    eapply sepEntails_trans';  [eapply Op_wp_error2|].
    eapply sepEntails_trans'; [eapply  (wp_ctx _ _ (fun s => EApp s (EVal (VNat 8 )) )) ; constructor|].
     eapply sepEntails_trans'; [eapply Lam_wp|].
       eapply sepEntails_trans'; [eapply App_wp|].
       eapply sepEntails_trans'; [eapply Op_wp|];
       [done| eapply sepEntails_refl].
Qed.


Definition EPhitest : val -> sepProp := (fun _ => Ex l, l ~> (VNat 0)).
Lemma testAllocfailwp:
EMP |~wp (ESeq (EThrow (EVal (VNat 8))) (EAlloc (EVal (VNat 10)))) Phi1 EPhi1.
Proof. unfold Phi1, EPhi1. 
  eapply sepEntails_trans';[eapply Seq_wp_error| eapply sepEntails_refl ].
Qed.
Definition alloc_load :=
(ELet "l" (EAlloc (EVal (VNat 0))) 
        (ELoad (EVar "l"))).

Lemma alloc_load_wp:  
EMP |~ wp alloc_load EPhitest EPhitest.
Proof.
   unfold alloc_load, Phi8, EPhitest.
   eapply sepEntails_trans'; [eapply Let_wp|].
   eapply sepEntails_trans; [eapply Alloc_wp|].
   eapply wp_mono; intros vret; eapply sepExist_elim; intros x; eapply sepPure_elim; intros ->.
   - simpl. 
   eapply sepEntails_trans; [eapply Load_wp|].
   eapply wp_mono; intros vret;   eapply sepPure_elim; intros ->; eapply sepExist_intro_alt; eapply sepEntails_refl.
   -eapply sepEntails_trans'; [eapply Throw_Val_wp|]; eapply sepExist_intro_alt; eapply sepEntails_refl.
Qed.
Definition alloc_throw :=
(ESeq (EAlloc (EVal (VNat 0))) 
        (EThrow (EVal (VNat 8)))).


Lemma alloc_throw_lemma:  
EMP |~ wp alloc_throw EPhitest EPhitest.
Proof.
   unfold alloc_throw, Phi8, EPhitest.

   eapply sepEntails_trans'; [eapply Seq_wp|].
   eapply sepEntails_trans; [eapply Alloc_wp|].
   eapply wp_mono; intros vret; eapply sepExist_elim; intros x; eapply sepPure_elim; intros ->.
   - eapply sepEntails_trans'; [eapply Throw_Val_wp|]. eapply sepExist_intro_alt, sepEntails_refl.
   -eapply sepExist_intro_alt, sepEntails_refl.
Qed.

Definition throw_alloc :=
(ESeq (EThrow (EVal (VNat 8)))
(EAlloc (EVal (VNat 0))) ).

Lemma throw_alloc_lemma:  
EMP |~ wp throw_alloc (fun _ => sepFalse) (fun _ => EMP).
Proof.
   unfold throw_alloc, Phi8, EPhitest.
   eapply sepEntails_trans'; [eapply Seq_wp|].
   eapply sepEntails_trans'; [eapply Throw_Val_wp|].
   eapply sepEntails_refl.
Qed.






Definition simplified8 :=
(ELet "l" (EAlloc (EVal (VNat 0))) 
     (ESeq (EStore (EVar "l") (EVal (VNat 10)))    (ELoad (EVar "l")))).
Lemma test8wp:  
EMP |~ wp simplified8 Phi8 EPhitest.
Proof.
  (* unfold simplified8, Phi8, EPhitest.
  eapply sepEntails_trans'; [eapply Let_wp|].
  eapply sepEntails_trans; [eapply Alloc_wp|].
  eapply wp_mono; intros vret;  apply sepExist_elim; intros l; apply sepPure_elim; intros ->;simpl.  
    -eapply sepEntails_trans'; [eapply Seq_wp|].
      eapply sepEntails_trans; [eapply (Store_wp _ _ _ )|]. 
      eapply wp_mono; intros vret. 
      * apply sepPure_elim; intros -> .
      eapply sepEntails_trans; [eapply Load_wp|]. unfold EPhi8.
      eapply wp_mono; intros vret; eapply sepPure_elim; intros ->; eapply sepExist_intro_alt; eapply sepEntails_refl.

      *  eapply sepPure_elim; intros ->; eapply sepExist_intro_alt; eapply sepEntails_refl.
    -
      (* *  eapply sepEntails_refl.  [apply sepPure_elim; intros ->|eapply sepEntails_refl].  *)


    - eapply sepEntails_trans'; [eapply Throw_Val_wp|]. unfo
 
     eapply sepEntails_trans'; [eapply Seq_wp|].

      eapply sepEntails_trans; [eapply (Store_wp _ _ _ EPhi8)|]. unfold EPhi8.
      eapply wp_mono; intros vret;  [apply sepPure_elim; intros ->|eapply sepEntails_refl]. 
      eapply sepEntails_trans; [eapply Load_wp|].
      eapply wp_mono; intros vret; eapply sepPure_elim; intros ->; eapply sepExist_intro_alt; eapply sepEntails_refl.
    Restart. *)
  unfold simplified8, Phi8, EPhitest, ELet.
  eapply sepEntails_trans';[eapply wp_ctx;constructor|].
  eapply sepEntails_trans;[eapply Alloc_wp|].
  eapply wp_mono; intros vret;  apply sepExist_elim; intros l; apply sepPure_elim; intros ->;simpl.
  - eapply sepEntails_trans';[eapply (wp_ctx _ _ (fun x => EApp x (EVal (VLoc l)) ));constructor| ].
  eapply sepEntails_trans';[eapply Lam_wp|]. 
  eapply sepEntails_trans';[eapply App_wp|]. simpl. 
  eapply sepEntails_trans';[eapply Seq_wp|].
  eapply sepEntails_trans;[eapply Store_wp|]. 
  eapply wp_mono.

  eapply wp_mono; intros vret;   apply sepPure_elim; intros ->;simpl.
  admit.
  - eapply sepEntails_trans';[eapply App_wp_error |]. unfold EPhitest. eapply sepExist_intro_alt, sepEntails_refl.
   
   



Qed.


  
Lemma test8wp:  
EMP |~ wp test8_expr Phi8 EPhitest.
Proof.
  unfold test8_expr, Phi8, EPhi8, ELet.
  eapply sepEntails_trans'; [eapply wp_ctx;constructor|].
  eapply sepEntails_trans; [eapply Alloc_wp|]. eapply wp_mono; intros vret.
  (* eapply sepEntails_trans; [eapply Alloc_wp|]. *)

  -eapply sepEntails_trans';[eapply (wp_ctx _ _ (fun x => EApp x ( (EVal (vret)))) );constructor|]. 
  eapply sepEntails_trans';[eapply Lam_wp|].
  eapply sepEntails_trans';[eapply App_wp|]. simpl.

  (* unfold ELet.  *)
  (* eapply sepEntails_trans';[eapply Let_wp|]. simpl. *)
  (* eapply sepEntails_trans; [eapply (Alloc_wp) |].  eapply wp_mono. *)
   intros vret'. apply sepExist_elim; intros l.
    apply sepPure_elim; intros ->.
    eapply sepEntails_trans';[eapply Seq_wp|].
    eapply sepEntails_trans';[eapply TryCatch_wp|].
    eapply sepEntails_trans';[eapply Seq_wp|].
    eapply sepEntails_trans;[eapply (Store_wp l (VNat 0) (VNat 10)  (fun vret : val => @[ vret = VLoc l ] ** l ~> VNat 10))|].
    eapply wp_mono; intros vret; apply sepPure_elim;  intros ->.
    +
     eapply sepEntails_trans'; [eapply Throw_Val_wp|].
     eapply sepEntails_trans'; [apply (wp_ctx _ _ (fun x => EApp x (EVal (VNat 8))) ); constructor|].
     eapply sepEntails_trans'; [eapply Lam_wp|].
     eapply sepEntails_trans'; [eapply App_wp|]. simpl.
     eapply sepEntails_trans'; [eapply Val_wp|].
     eapply sepEntails_trans; [eapply Load_wp|].
     eapply wp_mono; intros vret; apply sepPure_elim; intros ->; eapply sepExist_intro_alt; eapply sepEntails_refl.
    +intros vret.  apply sepPure_elim.  intros ->.
     (* eapply sepEntails_trans'; [eapply Throw_Val_wp|]. *)
     eapply sepEntails_trans'; [apply (wp_ctx _ _ (fun x => EApp x (EVal (VLoc l))) ); constructor|].
     eapply sepEntails_trans'; [eapply Lam_wp|].
     eapply sepEntails_trans'; [eapply App_wp|]. simpl.
     eapply sepEntails_trans'; [eapply Val_wp|]. unfold EPhi8.
     eapply sepEntails_trans; [eapply Load_wp|]. 
     eapply wp_mono; intros vret''; apply sepPure_elim; intros ->; eapply sepExist_intro_alt; eapply sepEntails_refl.
  -
   intros vret'. apply sepExist_elim; intros l.
     apply sepPure_elim.  intros ->. 






(*predicates*)
Fixpoint is_list (xs : list nat) (v : val) : Prop :=
match xs with
| nil => v = VNat 0
| x :: xs' =>
    exists tail,
      v = VPair (VNat x) tail /\
      is_list xs' tail /\ not (Nat.eq x 0)
end.

Fixpoint find_index (v : nat) (xs : list nat) : option nat :=
match xs with
| nil => None
| x :: xs' =>
    if Nat.eqb v x then Some 1
    else match find_index v xs' with
         | Some k => Some (S k)
         | None => None
         end
end.



(*[is_list xs l ** v<>0 ] EApp
    (EApp Find_Safe (EVal (VNat v)))
    l [r.(find_index v xs =some k)->k/\(find_index(v,xs)=None)->r=0]*)

(*[is_list xs l ** v<>0 ] EApp
    (EApp Find_Safe (EVal (VNat v)))
    l [r.(find_index v xs =some k)-> succes kk/\(find_index(v,xs)=None)->error v]*)