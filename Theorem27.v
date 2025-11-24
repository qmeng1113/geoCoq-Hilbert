Require Export Theorems_Cong.
Require Import micromega.Lia.
Require Export Coq.Lists.List. 

Import ListNotations. 


(* 三角形每一边恒小于其他两边之和 *)

(* AB+CD=EF *)
Definition SumS A B C D E F := exists P Q R, A<>B /\ C<>D /\ E<>F /\
  BetH P Q R /\ CongH P Q A B /\ CongH Q R C D /\ CongH P R E F.


Corollary triangle_le : forall A B C D E, ~ColH A B C -> 
  SumS A C B C D E -> lelinese A B D E.
Proof.
  intros. pose proof H.
  apply not_ColH in H as [H[HA HB]]. 
  pose proof (BetH_2 A C HA). 
  destruct H2 as [P]. assert(C<>P).
  { apply BetH_diff_P in H2. tauto. }
  pose proof (CongH_1 B C C P HB H3).
  destruct H4 as [B'[]]. 
  apply SamePoint_Ipsilateral_P in HA.
  apply exc_Ipsilateral_P in H4.
  pose proof (BetH_Ipsilateral_P A C P A B' H2 HA H4).
  assert(~ColH A C B). { n_ColH_P. }
  pose proof H6. apply BetH_diff_P in H8 as [H8[]].
  pose proof H6. apply BetH_1_1 in H11.
  pose proof (ColH_n_ColH A C B B' H9 H10 H7 H11) as [].
  assert(~ColH B' B A). { n_ColH_P. }
  apply SamePoint_Ipsilateral_P in H.
  assert(B'<>B). { apply not_ColH in H12. tauto. }
  apply SamePoint_Ipsilateral_P in H15.
  pose proof H6 as H6'.
  apply BetH_1_3 in H6.
  pose proof(Seg_in_Angle' B' B A B' A C H14 H15 H H6).
  apply InAngle_gr in H16. 
  assert(~ColH B C B'). { n_ColH_P. }
  pose proof (Theorem11 B C B' H17 H5).
  apply gr_exc in H16.
  pose proof (angle_trans_1 B' B A C B B' C B' B H13 H16 H18).
  assert(~ColH B B' C). { n_ColH_P. }
  pose proof H20. apply CongH_4_self in H21.
  apply BetH_Ipsilateral in H6.
  pose proof (CongH_4_CongaH2 B B' C B B' C A H20 H20 H21 H6).
  apply gr_exc in H19.
  assert(grangle B' B A B B' A). { 
  eapply angle_trans_1; eauto. n_ColH_P. } 
  apply gr_exc'' in H23.
  assert(~ColH A B B'). { n_ColH_P. }
  apply Cor_Theorem23 in H24; auto. 
  destruct H0 as [A'[C'[B'']]]. 
  destruct H0 as [H0A[H0B[H0C[H0[H25[]]]]]].
  pose proof H0 as H0'. pose proof H6'.
  pose proof H0'. apply BetH_1_1 in H0'.
  assert(CongH A' B'' A B'). 
  { apply (CongH_3 A' C' B'' A C); auto.
    apply (CongH_transitivity C' B'' C B C B'); auto.
    apply BetH_diff23 in H0; auto.
    apply CongH_1_1 in H26; tauto.
    apply CongH_1_1 in H5; tauto. }
  apply BetH_1_2 in H29.
  apply CongH_symmetry in H27; auto. 
  assert(CongH D E A B'). {
  apply (CongH_transitivity D E A' B'' A B'); auto. }
  apply le_grseg in H24. 
  pose proof (seg_trans_3 D E A B' A B H0C H31 H24).
  apply gr_leseg in H32. auto.
Qed.

Parameter dP:Point.

Class Pc := {
  Pc_fun : list Point;
  Pc_L : Line;
  Pc_ColH : forall A, In A Pc_fun -> Incid A Pc_L;
  Pc_noteq : forall n m, n<>m -> n<length Pc_fun 
             -> m < length Pc_fun ->
            (nth n Pc_fun dP) <> (nth m Pc_fun dP)
}.

(* 定义点列合同*)
Definition CongH_Pc (x y :Pc) : Prop := 
  (length (@Pc_fun x) = length (@Pc_fun y))
  /\ forall m1 m2, m1<>m2 -> 
   m1 < length (@Pc_fun x) -> m2 < length (@Pc_fun x) -> 
  CongH (nth m1 (@Pc_fun x) dP) (nth m2 (@Pc_fun x) dP) 
  (nth m1 (@Pc_fun y) dP) (nth m2 (@Pc_fun y) dP).
 
Definition diff_th (A B C : Point) := A<>B /\ A<>C /\ B<>C.

Lemma Cong_diff : forall A B C A' B' C', A'<>B' -> BetH A B C ->
  CongH A B A' B' -> CongH A C A' C' -> B'<>C'.
Proof.
  intros. pose proof H0.
  apply BetH_diff_P in H3 as [?[]]. 
  assert (grlinese A C A B).
  { red. repeat split; auto.
    exists C. split; auto.
    apply CongH_self. auto. }
  pose proof (seg_trans_2 A C A B A' B' H H6 H1).
  apply gr_notCongH in H7. IST.  
Qed.



Lemma Cong_bet : forall A B C A' B' C', A'<>B' -> A'<>C' ->
  CongH A B A' B' -> CongH A C A' C' -> CongH B C B' C' ->
  BetH A B C -> BetH A' B' C'.
Proof.
  intros. assert(B'<>C'). { eapply Cong_diff; eauto. }
  destruct ( classic (ColH A' B' C')).
  - pose proof H4. apply BetH_diff_P in H7 as [HA[HB]].
    assert(BetH A' C' B' \/ BetH B' A' C' \/ BetH A' B' C') as [].
    { apply Theorem4_1; auto. }
    + pose proof (CongH_3_exists A B C A' C' H4 H0 H2) as [Q[?[]]].
      pose proof H8. apply BetH_Ipsilateral in H12.
      pose proof H9. apply BetH_Ipsilateral in H13.
      pose proof (CongH_only A B A' C' HA H0) as [Q'[]]. 
      apply exc_Ipsilateral_P in H13. 
      assert(Q'=Q). { apply H15. tauto. }
      assert(Q'= B'). { apply H15. tauto. }
      subst. auto.
    + destruct H8.
      pose proof (CongH_3_exists A B C A' C' H4 H0 H2).
      destruct H9 as [Q[H9[]]].
      pose proof H9 as H7'.
      apply BetH_1_3 in H9. 
      apply BetH_Ipsilateral in H9.
      apply BetH_1_3 in  H8. 
      apply BetH_Ipsilateral in H8.
      assert(C' <> A'). { auto. } 
      apply exc_Ipsilateral_P in H9.
      assert(C<>B). { auto. }
      pose proof (CongH_only C B C' A' H13 H12).
      destruct H14 as [Q'[]].
      assert(Q'=Q). { apply H15. apply CongH_1_1 in H11. tauto. }
      assert(Q'=B'). { apply H15. apply CongH_1_1 in H3. tauto. }
      subst. auto. tauto.
  - assert(SumS A' B' C' B' A' C').  
    { exists A, B, C. repeat split; auto. 
      apply CongH_1_1 in H3; tauto. }
    apply (triangle_le A' C' B' A' C') in H7.
    apply CongH_self in H0. apply le_grseg in H7.
    apply gr_notCongH in H7. tauto. n_ColH_P.
Qed. 


Lemma Cong_colh : forall A B C A' B' C', diff_th A B C ->
  CongH A B A' B' -> CongH A C A' C' -> CongH B C B' C' ->
  ColH A B C -> ColH A' B' C'.
Proof.
  intros.  destruct H as [HA[HB ]]. 
  destruct (classic (A'=B')). 
  rewrite H4. apply ColH_tP. 
  destruct (classic (A'=C')).  
  rewrite H5. pose proof (ColH_tP C' B'). ColH_P. 
  destruct (classic (B'=C')). 
  rewrite H6. pose proof (ColH_tP C' A'). ColH_P. 
  assert(BetH A C B \/ BetH B A C \/ BetH A B C) as [?|[?|?]]. 
  { apply Theorem4_1; auto. }
  - apply (Cong_bet A C B A' C' B') in H7; auto.
    apply BetH_1_1 in H7. ColH_P. 
    apply CongH_1_1; auto.
  - apply (Cong_bet B A C B' A' C') in H7; auto.
    apply BetH_1_1 in H7. ColH_P.
    apply CongH_1_1; auto.
  - apply (Cong_bet A B C A' B' C') in H7; auto. 
    apply BetH_1_1 in H7. auto. 
Qed.



Lemma Cong_uncolh : forall A B C A' B' C', diff_th A' B' C' -> 
  CongH A B A' B' -> CongH A C A' C' -> CongH B C B' C' ->
  ~ ColH A B C -> ~ ColH A' B' C'.
Proof.
  intros. intro. pose proof H as [?[]].
  pose proof H3. apply not_ColH in H8 as [?[]].
  apply (Cong_colh A' B' C' A B C) in H4; auto;
  try apply CongH_symmetry; auto. 
Qed.


Lemma Cong_Ips : forall A B C A' B' C', A <> B -> 
  A'<>B' -> A'<>C' -> B'<>C' -> CongH A B A' B' -> CongH A C A' C'
  -> CongH B C B' C' -> 
  Ipsilateral_P A B C -> Ipsilateral_P A' B' C'.
Proof.
  intros. apply Ipsilateral_P_B in H6 as []; auto.
  - apply (Cong_bet A B C A' B' C') in H6; auto.
    apply BetH_1_3 in H6.
    apply BetH_Ipsilateral; auto.
  - apply (Cong_bet B A C B' A' C') in H6; auto.
    apply BetH_1_3 in H6. apply exc_Ipsilateral_P.
    apply BetH_Ipsilateral. auto.
    apply CongH_1_1; auto. 
Qed.


Theorem Theorem27 : forall (x y : Pc) (n0 n1 n2 : nat), CongH_Pc x y -> 
  n0 < length (@Pc_fun x) -> n1 < length (@Pc_fun x) -> 
  n2 < length (@Pc_fun x) -> 
  BetH (nth n0 (@Pc_fun x) dP) ((nth n1 (@Pc_fun x) dP))(nth n2 (@Pc_fun x) dP) ->
  BetH (nth n0 (@Pc_fun y) dP) ((nth n1 (@Pc_fun y) dP))(nth n2 (@Pc_fun y) dP).
Proof.
  intros. set (nth n0 (@Pc_fun x) dP) as A. 
  set (nth n1 (@Pc_fun x) dP) as B. 
  set (nth n2 (@Pc_fun x) dP) as C. 
  set (nth n0 (@Pc_fun y) dP) as A0. 
  set (nth n1 (@Pc_fun y) dP) as B0. 
  set (nth n2 (@Pc_fun y) dP) as C0. 
  destruct H. pose proof H3. 
  apply BetH_diff_P in H5 as [?[]].
  assert(n0<>n1/\n0<>n2/\n1<>n2). { repeat split; IST. }
  assert(CongH A B A0 B0 /\ CongH A C A0 C0 /\ CongH B C B0 C0).
  { subst. repeat(split); apply H4; tauto. }
  apply (Cong_bet A B C); try tauto; apply Pc_noteq; 
  try tauto; rewrite <- H; auto.
Qed. 
