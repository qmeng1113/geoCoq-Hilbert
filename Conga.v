(* 角的合同 *)

Require Export Cong.
Require Export Ip_He.


(* 角的合同 *)
Parameter CongaH : Point -> Point -> Point -> 
  Point -> Point -> Point -> Prop.

(* 角迁移的存在性 *)
Axiom CongH_4_exists : forall A B C P' A' B', 
  ~ ColH A B C -> ~ ColH A' B' P' -> 
  exists C', Ipsilateral_S A' B' C' P' /\ 
  CongaH A B C A' B' C'.

(* 角迁移的唯一性 *)
Axiom CongH_4_unique : forall A B C P' A' B' C' D' , 
  ~ ColH A B C -> ~ ColH A' B' P' -> 
  Ipsilateral_S A' B' C' P' -> Ipsilateral_S A' B' D' P' ->
  CongaH A B C A' B' C' -> CongaH A B C A' B' D' -> 
  Ipsilateral_P C' D' B'.

(* 每一个角都和它自己合同 *)
Axiom CongH_4_self : forall A B C, ~ ColH A B C -> 
  CongaH A B C A B C.

Axiom CongH_4_exc : forall A B C D E F, 
  CongaH A B C D E F -> CongaH A B C F E D /\ 
  CongaH C B A D E F /\ CongaH C B A F E D.

(* 由于未定义角，需额外补充公理 *)
Axiom CongH_4_CongaH : forall A B C D E F A' C' D' F', 
  ~ ColH A B C -> ~ ColH D E F ->
  CongaH A B C D E F -> Ipsilateral_P A A' B -> 
  Ipsilateral_P C C' B -> Ipsilateral_P D D' E -> 
  Ipsilateral_P F F' E -> CongaH A' B C' D' E F'.

Axiom CongH_5 : forall A B C A' B' C', 
  ~ ColH A B C -> ~ ColH A' B' C' -> 
  CongH A B A' B' -> CongH A C A' C' -> 
  CongaH B A C B' A' C' -> 
  CongaH A B C A' B' C'.

(* 三角形两边及其夹角相等,则另外两个角也相等 *)
Corollary Cor_CongH_5 : forall A B C A' B' C', 
  ~ ColH A B C -> ~ ColH A' B' C' -> 
  CongH A B A' B' -> CongH A C A' C' -> 
  CongaH B A C B' A' C' -> 
  CongaH A C B A' C' B'. 
Proof.
  intros. apply CongH_5; try n_ColH_P; auto.
  apply CongH_4_exc. auto.
Qed.

Corollary CongH_5_cor : forall A B C A' B' C', 
  ~ ColH A B C -> ~ ColH A' B' C' -> 
  CongH A B A' B' -> CongH A C A' C' -> 
  CongaH B A C B' A' C' -> 
  CongaH A B C A' B' C' /\ CongaH A C B A' C' B'. 
Proof.
  intros. split.
  apply CongH_5; auto.
  apply Cor_CongH_5; auto.
Qed.

Corollary CongaH_exc' : forall A B C, ~ ColH A B C 
  -> CongaH A B C C B A. 
Proof.
  intros. apply CongH_4_self in H. 
  apply CongH_4_exc in H. tauto.
Qed.


Corollary CongH_4_CongaH1 : forall A B C A' C', 
  ~ColH A B C -> Ipsilateral_P A A' B ->
  Ipsilateral_P C C' B -> CongaH A B C A' B C'.
Proof.
  intros. pose proof (CongH_4_self A B C H).
  eapply CongH_4_CongaH; eauto; 
  apply SamePoint_Ipsilateral_P;
  apply not_ColH in H; try tauto. IST.
Qed.

Corollary CongH_4_CongaH2 : forall A B C A' B' C' D', 
  ~ColH A B C -> ~ColH A' B' C' -> 
  CongaH A B C A' B' C' -> 
  Ipsilateral_P D' C' B' -> CongaH A B C A' B' D'.
Proof. 
  intros. apply exc_Ipsilateral_P in H2.
  eapply CongH_4_CongaH; eauto;
  apply SamePoint_Ipsilateral_P.
  apply not_ColH in H; tauto.
  apply not_ColH in H. IST.
  apply not_ColH in H0. tauto.
Qed.


Corollary CongH_4_CongaH3 : forall A B C A' B' C' D D',
  ~ColH A B C -> ~ColH A' B' C' 
  -> Ipsilateral_P C D B
  -> Ipsilateral_P C' D' B' 
  -> CongaH A B C A' B' C'
  -> CongaH A B D A' B' D'.
Proof.
  intros. eapply CongH_4_CongaH; eauto;
  apply SamePoint_Ipsilateral_P.
  apply not_ColH in H; tauto.
  apply not_ColH in H0; tauto.
Qed.

Corollary CongH_4_CongaH4 : forall A B C A' B' C' D D',
  ~ ColH A B C -> ~ColH A' B' C' 
  -> Ipsilateral_P A D B
  -> Ipsilateral_P A' D' B'
  -> CongaH A B C A' B' C'
  -> CongaH D B C D' B' C'.
Proof.
  intros. apply CongH_4_exc in H3 as [H3'[]].
  apply CongH_4_exc.
  eapply CongH_4_CongaH3; eauto; n_ColH_P.
Qed.

Corollary CongH_4_CongaH5 : forall A B C A' B' C' D',
  ~ColH A B C -> ~ColH A' B' C' 
  -> Ipsilateral_P A' D' B' 
  -> CongaH A B C A' B' C'
  -> CongaH A B C D' B' C'.
Proof.
  intros. pose proof H.
  apply not_ColH in H as [].
  apply SamePoint_Ipsilateral_P in H.
  eapply CongH_4_CongaH4; eauto.
Qed.

Corollary CongH_4_CongaH6 : forall A B C C',
  ~ColH A B C ->  Ipsilateral_P C C' B -> 
  CongaH A B C A B C'.
Proof.
  intros. pose proof H. 
  apply CongH_4_self in H.
  eapply CongH_4_CongaH2 in H; eauto.
  apply exc_Ipsilateral_P. auto.
Qed.

Lemma CongaH_Ipsilateral_P : forall A B C C', 
  Ipsilateral_S A B C' C -> 
  CongaH A B C A B C' -> Ipsilateral_P C C' B.
Proof. 
  intros. pose proof H.
  apply Ipsilateral_S_notline in H as [].
  pose proof (SamePoint_Ipsilateral_S A B C H2).
  pose proof (CongH_4_self A B C H2).
  eapply CongH_4_unique; eauto.
Qed.


(* 线段迁移的唯一性 *)

Lemma unColH_Ipsilateral_P' : forall A O B B',
  ~ ColH A O B ->
  Ipsilateral_P B B' O -> ~ ColH A O B'.
Proof.
  intros. intro. destruct H0 as [H0' [H0 []]].
  destruct H1,H2.
  apply (line_eq B' O x x0) in H0; try tauto.
  subst. apply H. exists x0; tauto.
Qed.

Lemma unColH_Ipsilateral_P : forall A O B A' B', 
  ~ ColH A O B -> Ipsilateral_P A A' O -> 
  Ipsilateral_P B B' O -> ~ ColH A' O B'.
Proof.
  intros. apply (unColH_Ipsilateral_P' A) in H1; auto.
  assert(~ColH B' O A). { n_ColH_P. }
  apply unColH_Ipsilateral_P' with (B' := A') in H2; auto.
  n_ColH_P. 
Qed.


Corollary Only_CongH : forall A B A' P B' B'', A <> B -> A' <> P -> 
  Ipsilateral_P B' P A' -> Ipsilateral_P B'' P A'->
  CongH A B A' B' -> CongH A B A' B'' -> B'=B''. 
Proof.
  intros. 
  assert (A'<>B'). { destruct H1. auto. }
  assert (A'<>B''). { destruct H2. auto. }
  assert(CongH A' B' A' B'').
  apply CongH_2_exc with A B; auto.
  apply exists_unColH in H5 as [C'].
  assert(A'<>C'). { 
  apply not_ColH in H5. tauto. } 
  pose proof H8 as H8'. apply CongH_self in H8. 
  pose proof (Common_Ipsilateral_P B' B'' P A' H1 H2).
  assert (~ColH B' A' C'). { n_ColH_P. }
  assert (C'<>A'). { auto. }
  apply SamePoint_Ipsilateral_P in H11. 
  assert(CongaH B' A' C' B'' A' C'). {
  apply CongH_4_CongaH1; auto. }
  assert(~ColH B'' A' C'). { 
  eapply unColH_Ipsilateral_P; eauto. }
  assert ( Ipsilateral_S A' C' B'' B'). {
  apply exc_Ipsilateral_S'. 
  eapply Ipsilateral_P_S; eauto. n_ColH_P. 
  apply exc_Ipsilateral_P. auto. }
  assert(Ipsilateral_P B' B'' C').
  { eapply CongaH_Ipsilateral_P; eauto.
    apply Cor_CongH_5; auto. n_ColH_P. }
  destruct H15 as [H15A[H15B[]]].
  destruct H9 as [H9A[H9B[]]].
  destruct H15,H9.
  destruct (classic (B'=B'')); auto.
  apply (line_eq B' B'' x x0) in H18; try tauto.
  subst. destruct H5. exists x0; tauto.
Qed.



Lemma CongH_Ips_P : forall A B P, 
  CongH A B A P -> Ipsilateral_P P B A -> B = P.
Proof.
  intros. pose proof H0. 
  destruct H0 as [H0A[H0B[]]].
  assert(A<>B). { auto. }
  pose proof H3. apply CongH_self in H3.
  apply (Only_CongH A B A B); auto. 
  apply SamePoint_Ipsilateral_P; auto.
Qed.

Lemma CongH_only : forall A B A' P, A <> B -> A' <> P -> 
  exists! B', Ipsilateral_P  B' P A' /\ CongH A B A' B'.
Proof.
  intros. destruct (CongH_1 A B A' P) as [B'[]]; auto.
  exists B'. split; auto. intros.
  apply (Only_CongH A B A' P); tauto.
Qed.

Corollary CongH_3_exists : forall A B C A' C' , 
  BetH A B C -> A'<>C' -> CongH A C A' C' -> 
  exists B', BetH A' B' C' /\ 
  CongH A B A' B' /\ CongH B C B' C'.
Proof.
  intros. pose proof H. 
  apply BetH_diff_P in H as [H'[]].
  destruct (CongH_1 A B A' C') as [B'[]]; auto.
  assert(A'<>B'). { destruct H4. auto. }
  apply BetH_2 in H6 as [P]. pose proof H6.
  apply BetH_diff_P in H7 as [H8A[H8B]].
  destruct (CongH_1 B C B' P) as [C''[]]; auto.
  apply exc_Ipsilateral_P in H8.
  apply SamePoint_Ipsilateral_P in H8A.
  assert(BetH A' B' C'').
  { eapply BetH_Ipsilateral_P; eauto. } 
  assert( CongH A C A' C''). {
  eapply CongH_3; eauto. } 
  destruct (CongH_1 A C A' C') as [x[]]; auto.
  assert(x=C'). { apply (Only_CongH A C A') with x; auto. 
  destruct H12. auto.
  apply SamePoint_Ipsilateral_P; auto.
  destruct H12; auto. 
  apply exc_Ipsilateral_P; auto. } 
  assert (x=C''). { apply (Only_CongH A C A') with C'; auto.
  apply BetH_Ipsilateral in H10.
  apply exc_Ipsilateral_P in H4.
  eapply Common_Ipsilateral_P; eauto. }
  subst. exists B'. tauto.
Qed.


Lemma CongH_BetH : forall A B C A' B' C', 
  BetH A B C -> BetH A' B' C' -> 
  CongH A C A' C' -> CongH A B A' B' -> CongH B C B' C'.
Proof.
  intros. pose proof H0. 
  apply BetH_diff_P in H3 as [H3A[H3B]].
  pose proof (CongH_3_exists A B C A' C' H H3B H1).
  destruct H4 as [B''[H4A[]]].
  apply BetH_Ipsilateral in H0.
  apply BetH_Ipsilateral in H4A.
  apply BetH_diff_P in H as [].
  destruct (CongH_1 A B A' C') as [P[]]; auto.
  apply exc_Ipsilateral_P in H0.
  apply exc_Ipsilateral_P in H4A.
  assert(P=B' /\ P=B'') as []. { split; 
  apply (Only_CongH A B A' C'); auto. }
  subst. tauto.
Qed. 





  
