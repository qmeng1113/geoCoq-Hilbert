Require Export Conga.
Require Export In_OutAngle.

(* 定义：三角形合同 *)
Definition CongtH A B C A' B' C' := 
  ~ ColH A B C /\ ~ ColH A' B' C' /\
  CongH A B A' B' /\ CongH A C A' C' /\ 
  CongH B C B' C' /\ CongaH B A C B' A' C' /\ 
  CongaH A B C A' B' C' /\ CongaH A C B A' C' B'.


(* 直角 *)
Definition Right_angle A B C := ~ColH A B C /\ 
  forall C', BetH C B C' -> CongaH A B C A B C'.

(* 中点 *)
Definition MidPoint C A B := 
  BetH A C B /\ CongH A C B C.

Corollary exc_CongtH : forall A B C A' B' C', 
  CongtH A B C A' B' C' -> CongtH B A C B' A' C'.
Proof.
  intros. destruct H as [H [HA [HB [HC ]]]].
  destruct H0 as [H0 [H0A [H0B H0C]]].
  apply CongH_1_1 in HB. 
  apply CongH_4_exc in H0C. 
  red. repeat split; try tauto; n_ColH_P.
Qed. 

(* 定理11：若一个三角形中的两边合同，和这两边相对的两角也就合同，即：等腰三角形的底角相等 *)
  
Theorem Theorem11 : forall A B C, ~ ColH A B C -> 
  CongH A B B C -> CongaH B A C B C A.
Proof.
  intros. pose proof H. apply not_ColH in H1.
  destruct H1 as [H1A [H1B H1C]].
  pose proof (CongH_symmetry A B B C H1A H1C H0).
  assert (CongaH A B C C B A).
  { apply CongaH_exc'. auto. }
  apply CongH_1_1 in H0.
  apply (CongH_symmetry B A B C) in H1C; try tauto.
  apply (CongH_5 B A C B C A); try tauto; n_ColH_P. IST.
Qed.



(*  定理12: 三角形的合同定理一 *)
Theorem Theorem12 : forall A B C A' B' C', 
  ~ ColH A B C -> ~ ColH A' B' C' -> 
  CongH A B A' B' -> CongH A C A' C' ->
  CongaH B A C B' A' C' -> CongtH A B C A' B' C'.
Proof.
  intros. 
  assert(CongaH A B C A' B' C'). 
  { apply CongH_5; auto. }
  assert(CongaH A C B A' C' B').
  { apply Cor_CongH_5; auto. }
  repeat (try (split;auto)). 
  destruct (classic (CongH B C B' C')); auto.
  pose proof H. apply not_ColH in H as [H [H' H'']].
  pose proof H0. apply not_ColH in H0.
  destruct H0,H9. 
  pose proof (CongH_1 B C B' C' H'' H10).
  destruct H11 as [D'[]].
  assert(~ ColH B' D' A'). {
  intro. destruct H13. destruct H11 as [H11[H10'[]]].
  destruct H14. apply (line_eq D' B' x x0) in H11; try tauto.
  subst. apply H8. exists x0; tauto. }
  pose proof (CongH_4_CongaH2 A B C A' B' C' D' H7 H8 H4 H11).
  apply CongH_1_1 in H1. 
  destruct H1 as [H1[]].
  apply CongH_4_exc in H14 as [H14'[H14'' H14]].
  assert (Ipsilateral_S B' A' C' C'). { split. auto. intros. 
  assert(~Incid C' l). { intro.
  apply H8. exists l; tauto. }
  pose proof (SamePoint_Ipsilateral_L C' l H19). auto. } 
  apply exc_Ipsilateral_P in H11.
  pose proof (Ipsilateral_P_S A' B' C' D' H8 H11).
  apply exc_Ipsilateral_S in H18.
  apply exc_Ipsilateral_S' in H18. 
  assert(Ipsilateral_P C' D' A').
  { apply (CongH_4_unique B A C C' B' A' C' D'); auto; try n_ColH_P.
    apply Cor_CongH_5; auto. n_ColH_P. }
  destruct (classic(C'=D')). subst. auto.
  destruct H19 as [H21A [H21B [[x]]]].
  destruct H11 as [H11'[H11''[[x0]]]].
  apply (line_eq C' D' x x0) in H20; try tauto.
  subst. destruct H8. exists x0. tauto. 
Qed.
                                             

(* 定理13：三角形的合同定理二 *)
Theorem Theorem13 : forall A B C A' B' C', 
  ~ ColH A B C -> ~ ColH A' B' C' ->
  CongH A B A' B' ->  CongaH B A C B' A' C' -> 
  CongaH A B C A' B' C' -> CongtH A B C A' B' C'.
Proof.
  intros. apply Theorem12; auto. 
  destruct (classic (CongH A C A' C')); auto.
  pose proof H. apply not_ColH in H5. 
  destruct H5 as [H5A [H5B H5C]].
  pose proof H0. apply not_ColH in H5. 
  destruct H5 as [H5A' [H5B' H5C']].
  pose proof (CongH_1 A C A' C' H5B H5B'). 
  destruct H5 as [D' [H5 H6]].
  assert (~ ColH A' B' D'). { destruct H5. 
  pose proof (Incid_1 D' A' H5). 
  destruct H8 as [l [[H8A' H8B'] H8]].
  intro. destruct H9. 
  destruct H7 as [H7'[H7]]. destruct H7.
  assert(l=x). { apply H8;tauto. } 
  assert(l=x0). { apply H8;tauto. }
  rewrite H12 in H11. rewrite <- H11 in H9. 
  assert (ColH A' B' C'). { exists x0; tauto. } tauto. }
  assert(CongaH B A C B' A' D').
  eapply CongH_4_CongaH2 ; eauto; n_ColH_P. 
  pose proof (Theorem12 A B C A' B' D' H H7 H1 H6 H8). 
  assert(CongaH A B C A' B' D'). { red in H9. tauto. }
  assert ( Ipsilateral_S A' B' C' C'). 
  { red. split. auto. intros. 
  assert(~Incid C' l). 
  { intro. assert (ColH A' B' C').  
  { exists l;auto. } tauto. } 
  apply SamePoint_Ipsilateral_L. auto. }
  assert(Ipsilateral_S B' A' D' C'). {
  apply Ipsilateral_P_S; auto. n_ColH_P. } 
  apply exc_Ipsilateral_S' in H12.
  assert(Ipsilateral_P C' D' B').  
  { eapply (CongH_4_unique A B C C' A' B' C' D'); auto. }
  destruct (classic(C'=D')). subst. auto. 
  assert(ColH C' B' D') as []. { red in H13. tauto. }
  assert(ColH D' A' C') as []. { red in H5. tauto. }
  apply (line_eq C' D' x x0) in H14; try tauto. 
  subst. destruct H0. exists x0. tauto.
Qed.

(* 定理14：若角ABC合同于角A'B'C',则角ABC的邻补角角CBD也合同于角A'B'C的邻补角角C'B'D' *)

Theorem Theorem14 : forall A B C D A' B' C' D', 
  ~ ColH A B C -> ~ ColH A' B' C' -> 
  BetH A B D -> BetH A' B' D' -> 
  CongaH A B C A' B' C' -> CongaH C B D C' B' D'.
Proof.
  intros. pose proof H. 
  apply not_ColH in H4 as [H4A [H4B H4C]].
  pose proof H0. apply not_ColH in H4 as [H5A [H5B H5C]].
  assert (B<>A /\ B'<>A') as []. { split; auto. }
  destruct (CongH_1 B A B' A') as [A'' [H6A H6B]]; auto. 
  destruct (CongH_1 B C B' C') as [C'' [H7A H7B]]; auto.
  pose proof H2.
  apply BetH_diff_P in H6 as [H6[]].
  pose proof H1. 
  apply BetH_diff_P in H9 as [H9[]].
  destruct (CongH_1 B D B' D') as [D'' [H12A H12]]; auto.
  apply exc_Ipsilateral_P in H7A.
  apply exc_Ipsilateral_P in H6A.
  pose proof (unColH_Ipsilateral_P A' B' C' A'' C'' H0 H6A H7A).
  pose proof (SamePoint_Ipsilateral_P A B H4A).
  assert(C<>B) as H4C'. { auto. }
  pose proof (SamePoint_Ipsilateral_P C B H4C').
  assert(CongaH A B C A'' B' C''). {
  apply (CongH_4_CongaH A B C A' B' C'); auto. } 
  assert(CongtH B A C B' A'' C''). {
  apply Theorem12; auto; n_ColH_P. } 
  assert (CongH A C A'' C'' /\ CongaH B A C B' A'' C'') as [].
  { red in H17. tauto. }
  pose proof (BetH_Ipsilateral A B D H1).
  apply exc_Ipsilateral_P in H20.
  apply exc_Ipsilateral_P in H12A. 
  pose proof (BetH_Ipsilateral_P A' B' D' A'' D'' H2 H6A H12A).
  pose proof (BetH_Ipsilateral A'' B' D'' H21). 
  apply exc_Ipsilateral_P in H22.
  assert(Ipsilateral_P C C A). {
  apply SamePoint_Ipsilateral_P; auto. } 
  assert(Ipsilateral_P C'' C'' A''). {
  apply SamePoint_Ipsilateral_P. 
  apply not_ColH in H13. IST.  } 
  assert(CongaH D A C D'' A'' C''). {
  eapply CongH_4_CongaH; eauto; n_ColH_P. } 
  pose proof H1.
  apply BetH_1_1 in H26. 
  assert(CongH A D A'' D''). {
  eapply CongH_3; eauto.
  apply CongH_1_1; auto. }
  assert (~ColH A D C). { intro. 
  destruct H28 as [x0].
  apply BetH_1_1 in H1 as [].
  apply (line_eq A D x x0) in H10; try tauto.
  subst. apply H. exists x0; tauto. }
  assert (A''<>D''). { red in H22. IST. }
  assert (B'<>D''). { red in H12A. IST. } 
  apply BetH_1_1 in H21.
  destruct (ColH_n_ColH A'' B' C'' D'' ); auto.  
  assert(CongtH A D C A'' D'' C''). {
  apply Theorem12; auto. } 
  assert (CongH D C D'' C'' /\  CongaH A D C A'' D'' C'') as [].
  { red in H33. tauto. } apply BetH_1_3 in H1.
  pose proof (BetH_Ipsilateral D B A H1). 
  assert (C<>D). { apply not_ColH in H28. IST. }
  pose proof (SamePoint_Ipsilateral_P C D H37). 
  assert (Ipsilateral_P A'' B' D'').
  { repeat split; auto. destruct H22 as [?[?[]]]. ColH_P.
    intro. apply BetH_3 in H39. apply H39. apply BetH_1_3.
    eapply BetH_Ipsilateral_P; eauto. } 
  assert (Ipsilateral_P C'' C'' D''). { 
  apply SamePoint_Ipsilateral_P. apply not_ColH in H32. IST. } 
  assert( CongaH B D C B' D'' C''). {
  apply (CongH_4_CongaH A D C A'' D'' C'' B C B' C''); auto. }
  pose proof (ColH_n_ColH A D C B) as []; auto. ColH_P. 
  assert (CongH D B D'' B'). { apply CongH_1_1 in H12. tauto. }
  assert(CongtH D B C D'' B' C''). {
  apply Theorem12; auto. n_ColH_P. } 
  assert (CongaH D B C D'' B' C''). { red in H45. tauto. } 
  assert(Ipsilateral_P D D B). {
  apply SamePoint_Ipsilateral_P; auto. } 
  assert(Ipsilateral_P C C B). {
  apply SamePoint_Ipsilateral_P; auto. } 
  pose proof (exc_Ipsilateral_P D' D'' B' H12A).
  pose proof (exc_Ipsilateral_P C' C'' B' H7A).
  assert(CongaH D B C D' B' C'). {
  apply (CongH_4_CongaH D B C D'' B' C'' D C D' C'); auto. n_ColH_P. } 
  apply CongH_4_exc in H51. tauto.   
Qed.


(* 对顶角合同 *)
Corollary Cor1_Theorem14 : forall A B C A' C', ~ColH A B C -> 
  BetH A B A' -> BetH C B C'-> CongaH C' B A' A B C.
Proof.
  intros. pose proof H1.
  apply BetH_1_1 in H2.
  pose proof H1. apply BetH_diff_P in H1 as [H1[]].
  pose proof (ColH_n_ColH C B A C') as []; auto. n_ColH_P.
  apply BetH_1_3 in H3.
  assert(CongaH A B C' C' B A). 
  { apply CongaH_exc'; auto. n_ColH_P. }
  eapply Theorem14; eauto; n_ColH_P. 
Qed.

(* 直角存在 *)
  
Corollary Cor2_Theorem14 : exists A B C, Right_angle A B C.
Proof.
  pose proof Incid_3_2 as [A [O [B]]].
  pose proof H. apply not_ColH in H0 as [HA[HB HC]].
  pose proof (Point_Heteromeral_S A O B H) as [P ] .
  pose proof H0 as H'. apply Heteromeral_S_notline in H0. 
  destruct H0 as [H0' H0]. 
  pose proof (CongH_4_exists A O B P A O H H0) as [C' [H1 H1']].
  pose proof H1 as H0''. 
  apply different_Ipsilateral_S in H1 as [H1 [H2 H2']]. 
  pose proof (CongH_1 O B O C' HC H2) as [C [H3 H3']].
  pose proof H0''. apply Ipsilateral_S_notline in H4 as [H4 H4']. 
  pose proof (CongH_4_CongaH2 A O B A O C' C H H4 H1' H3).
  pose proof (Ipsilateral_Heteromeral_S A O P C' B H0'' H').
  apply exc_Ipsilateral_P in H3. assert(B<>O). { auto. }
  apply SamePoint_Ipsilateral_P in H7.
  pose proof (Ipsilateral_P_Heteromeral_S A O C' B C B H6 H3 H7).
  red in H8. pose proof HA. apply Incid_1 in H9 as [l0 [H8' H8'']].
  assert(Heteromeral_L C B l0). { apply H8;tauto. }
  red in H9. destruct H9 as [H9 [H9' [D [H10 H10']]]].
  destruct (classic (D=O)). 
  - exists A,O,B. red.
    split;auto. intros. rewrite H11 in H10'.
    apply BetH_1_3 in H12. 
    pose proof (unColH_Ipsilateral_P' A O C' C H4 H3).
    assert (Ipsilateral_P C'0 C O).
    { split. apply BetH_diff12 in H12. auto.
    split. red in H3; tauto.
    pose proof H12. pose proof H10'.
    apply BetH_1_1 in H12 as [].
    apply BetH_1_1 in H10' as [].
    apply (line_eq O B x x0) in HC; try tauto.
    subst. split. exists x0; tauto.
    apply BetH_Ips_P with (D := B); auto. }
    apply (CongH_4_CongaH2 A O B A O C C'0); auto. 
  - destruct (classic (Ipsilateral_P D A O)).
    + apply SamePoint_Ipsilateral_P in HA.  
      pose proof (unColH_Ipsilateral_P A O C' A C H4 HA H3).
      apply exc_Ipsilateral_P in H12. pose proof H13. 
      apply not_ColH in H14 as [H14 [H14' ]].
      assert(C<>O). { auto. } apply SamePoint_Ipsilateral_P in H16.
      pose proof (CongH_4_CongaH A O B A O C D B D C H H13 
      H5 H12 H7 H12 H16).
      assert(O<>D). { auto. } apply CongH_self in H18. 
      pose proof (unColH_Ipsilateral_P A O B D B H H12 H7). 
      pose proof (unColH_Ipsilateral_P A O C D C H13 H12 H16). 
      assert (CongtH O D B O D C).
      { apply Theorem12; auto; n_ColH_P. }
      assert(CongaH O D B O D C). { red in H21; tauto. }
      exists O,D,B. split; auto. n_ColH_P. intros.
      apply BetH_1_3 in H23.
      apply (Heteromeral_Heteromeral_P C'0 C) in H23; auto. 
      eapply CongH_4_CongaH2; eauto; n_ColH_P. 
    + unfold Ipsilateral_P in H12.
      apply not_and_or in H12 as []. tauto.
      apply not_and_or in H12 as []. tauto.
      apply not_and_or in H12 as [].
      destruct H12. exists l0. tauto.
      apply not_not in H12.
      apply BetH_1_3 in H12. apply SamePoint_Ipsilateral_P in HA.  
      pose proof (unColH_Ipsilateral_P A O C' A C H4 HA H3). 
      pose proof (Theorem14 A O B D A O C D H H13 H12 H12 H5).
      assert(O<>D). { auto. } apply CongH_self in H15.
      assert(~ColH O B D). { intro. apply Incid_1 in H11 as [x []].
      destruct H16 as [l1 ]. assert(x=l0). { apply H17;tauto. }
      assert(x=l1). { apply H17;tauto. } rewrite H19 in H18.
      rewrite H18 in H16. tauto. }
      assert(~ColH O C D). { intro. apply Incid_1 in H11 as [x []].
      destruct H17 as [l1 ]. assert(x=l0). { apply H18;tauto. }
      assert(x=l1). { apply H18;tauto. } rewrite H20 in H19.
      rewrite H19 in H17. tauto. }
      pose proof (Theorem12 O B D O C D H16 H17 H3' H15 H14).
      assert(CongaH O D B O D C). { red in H18;tauto. }
      exists O,D,B. split; auto. n_ColH_P. intros.
      apply BetH_1_3 in H20.
      apply ( Heteromeral_Heteromeral_P C'0 C) in H20; auto. 
      eapply CongH_4_CongaH2; eauto; n_ColH_P. 
Qed.


Corollary Theorem14_FourP : exists A B C D, ~ColH A B C /\ BetH A B D /\ 
  CongaH A B C D B C.
Proof.
  pose proof Cor2_Theorem14. destruct H as [A[B[C[]]]].
  assert(C<>B). { apply not_ColH in H. IST. }
  apply BetH_2 in H1 as [D]. pose proof H1.
  exists C,B,A,D. apply H0 in H1. 
  repeat split; auto. n_ColH_P.
  apply CongH_4_exc; auto.
Qed.



(* 定理15： *)

Lemma lem_Theorem15_1 : forall O H K L O' H' K' L', ~ColH H O K -> 
  ~ColH L O H -> ~ColH L O K ->
  ~ColH H' O' K' -> ~ColH L' O' H' -> ~ColH L' O' K' -> 
  Ipsilateral_S O L H K -> InAngle_Point L O K H -> OutAngle_Point L O H K
  -> Ipsilateral_S O' L' H' K' -> 
  CongaH L O H L' O' H' -> CongaH L O K L' O' K' -> CongaH H O K H' O' K'. 
Proof.
  intros. assert(O<>L). { apply not_ColH in H1 as []. auto. }
  assert(O'<>L'). { apply not_ColH in H4 as []. auto. }
  pose proof(CongH_1 O L O' L' H12 H13) as [L'' []].
  assert(O<>K). { apply not_ColH in H0. tauto. }
  assert(O'<>K'). { apply not_ColH in H3. tauto. }
  pose proof(CongH_1 O K O' K' H16 H17) as [K'' []].
  assert(K<>O). { auto. } assert(L<>O). { auto. }
  apply SamePoint_Ipsilateral_P in H20.
  apply SamePoint_Ipsilateral_P in H21.
  pose proof(joint_Inangle_Ray L O K L K H H7 H21 H20).
  destruct H22 as [I[]].  pose proof H23 as H23'. 
  assert(O<>I). { destruct H22 as [H22[]]. auto. } 
  assert(O'<>H'). { apply not_ColH in H4. tauto. }
  pose proof (CongH_1 O I O' H' H24 H25) as [I'[]].
  pose proof(unColH_Ipsilateral_P L O H L I H1 H21 H22).
  apply exc_Ipsilateral_P in H26.
  apply exc_Ipsilateral_P in H14. 
  pose proof(unColH_Ipsilateral_P L' O' H' L'' I' H4 H14 H26).
  pose proof (CongH_4_CongaH L O H L' O' H' L I L'' I' 
  H1 H4 H10 H21 H22 H14 H26).
  assert(CongtH O L I O' L'' I'). 
  { apply Theorem12; auto; n_ColH_P. }
  apply exc_Ipsilateral_P in H18.
  pose proof(unColH_Ipsilateral_P L' O' K' L'' K'' H5 H14 H18).
  pose proof (CongH_4_CongaH L O K L' O' K' L K L'' K'' 
  H2 H5 H11 H21 H20 H14 H18).
  assert(CongtH O L K O' L'' K''). { 
  apply Theorem12; auto; n_ColH_P. }
  assert(CongaH O L I O' L'' I' /\ CongH L I L'' I'). 
  { red in H31. tauto. }
  assert(CongaH O L K O' L'' K'' /\ 
  CongH L K L'' K''/\ CongaH O K L O' K'' L''). 
  { red in H34. tauto. } destruct H35, H36,H38.
  apply BetH_Ipsilateral in H23.
  apply SamePoint_Ipsilateral_P in H12.
  apply exc_Ipsilateral_S' in H9.
  assert(Ipsilateral_S L' O' I' K''). {
  eapply Ipsilateral_P_Ipsilateral_S; eauto. } 
  apply exc_Ipsilateral_S' in H40.
  assert(O'<>L''). { apply not_ColH in H29; IST. } 
  assert(ColH O' L' L''). { 
  destruct H14 as [H14'[?[]]]. ColH_P. } 
  pose proof (Ipsilateral_S_ColH O' L' I' K'' L'' H40 H41 H42).
  assert(K''<>L''). apply not_ColH in H32. IST.
  assert(Ipsilateral_S O' L'' K'' K''). {
  apply SamePoint_Ipsilateral_S. n_ColH_P. }  
  assert(CongaH O L I O' L'' K''). { 
  assert(O<>L). apply not_ColH in H1 as []. auto.  
  apply SamePoint_Ipsilateral_P in H46. 
  apply SamePoint_Ipsilateral_P in H41.
  apply SamePoint_Ipsilateral_P in H44.
  eapply CongH_4_CongaH; eauto; n_ColH_P. }
  assert(Ipsilateral_P I' K'' L''). {
  apply (CongH_4_unique O L I K'' O'); auto; n_ColH_P. }
  assert(L''<>K''). { auto. }
  pose proof (CongH_3_exists L I K L'' K'' H23' H48 H38). 
  destruct H49 as [P[H49[]]]. pose proof H23' as H23''.
  apply BetH_diff12 in H23'.
  destruct (CongH_only L I L'' K'') as [P'[]]; auto.
  assert(P'=P). { apply H53. split; auto.
  apply exc_Ipsilateral_P. apply BetH_Ipsilateral; auto. }
  assert(P'=I'). { apply H53. tauto. } subst. 
  assert(~ColH I O K ). 
  { apply (unColH_Ipsilateral_P H O K I K); auto. } 
   assert(~ColH I' O' K'').
  { apply (unColH_Ipsilateral_P H' O' K' I' K''); auto. }
  assert(CongH K O K'' O'). {
  apply CongH_1_1 in H19. tauto. }
  assert(CongH K I K'' I'). {
  apply CongH_1_1 in H51. tauto. }
  apply SamePoint_Ipsilateral_P in H16.
  apply BetH_1_3 in H23''.
  apply BetH_Ipsilateral in H23''.
  assert(O'<>K''). { apply not_ColH in H32. tauto. } 
  pose proof H58.
  apply SamePoint_Ipsilateral_P in H58.   
  apply BetH_1_3 in H49.
  apply BetH_Ipsilateral in H49.
  assert(CongaH O K I O' K'' I'). {
  eapply CongH_4_CongaH; eauto; n_ColH_P. } 
  assert(CongaH K O I K'' O' I' /\ CongaH K I O K'' I' O') as [].
  { apply CongH_5_cor; auto; n_ColH_P. }
  apply exc_Ipsilateral_P in H22. 
  apply exc_Ipsilateral_P in H26.
  apply exc_Ipsilateral_P in H18.
  assert(CongaH K O H K' O' H'). { 
  apply (CongH_4_CongaH K O I K'' O' I' K H K' H');
   auto; n_ColH_P. } 
  apply CongH_4_exc in H63. tauto.
Qed. 

Theorem Theorem15_1 : forall O H K L O' H' K' L', ~ColH H O K -> 
  ~ColH L O H -> ~ColH L O K ->
  ~ColH H' O' K' -> ~ColH L' O' H' -> ~ColH L' O' K' -> 
  Ipsilateral_S O L H K -> Ipsilateral_S O' L' H' K' -> 
  CongaH L O H L' O' H' -> CongaH L O K L' O' K' -> 
  CongaH H O K H' O' K'.
Proof.
  intros. pose proof (thAngle_In_Out O H K L H0 H6).
  destruct H10; destruct H10.
  - apply exc_Ipsilateral_S in H6. 
    apply exc_Ipsilateral_S in H7.
    assert(CongaH K O H K' O' H'). {
    eapply lem_Theorem15_1; eauto; n_ColH_P. } 
    apply CongH_4_exc in H12. tauto.
  - eapply lem_Theorem15_1; eauto.
Qed.
  
Theorem Theorem15_2 : forall O H K L O' H' K' L',  ~ColH H O K -> 
  ~ColH L O H -> ~ColH L O K -> ~ColH H' O' K' -> ~ColH L' O' H' 
  -> ~ColH L' O' K' -> Heteromeral_S O L H K -> 
  Heteromeral_S O' L' H' K' -> CongaH L O H L' O' H' 
  -> CongaH L O K L' O' K'  -> CongaH H O K H' O' K'.
Proof.
  intros. assert(H<>O). { apply not_ColH in H0;tauto. }
  assert(H'<>O'). { apply not_ColH in H3;tauto. }
  apply BetH_2 in H10 as [A]. apply BetH_2 in H11 as [B].
  pose proof H10. 
  apply BetH_diff_P in H10 as [H10'[H10'']].
  apply Incid_1 in H10 as [l0[]].
  assert(Heteromeral_S O L H A). { red. pose proof H1. 
  apply not_ColH in H1.
  destruct H1. split;auto. intros. assert(~Incid H l). {
  intro. assert(ColH L O H). { exists l. tauto. } tauto. }
  assert(~Incid A l). { intro. apply BetH_1_1 in H12.
  destruct H12. assert(l0=l). { apply H13;tauto. }
  assert(l0=x). { apply H13;tauto. } rewrite H21 in H20.
  rewrite <- H20 in H18. tauto. } 
  pose proof (Point_Heteromeral_L l H O A H16 H18 H19 H12).
  auto. } pose proof (Heteromeral_S_ComPoint O L A K H H14 H6).
  pose proof H11. 
  apply BetH_diff_P in H11 as [H11'[H11'']].
  apply Incid_1 in H11 as [l1[]].
  assert(Heteromeral_S O' L' H' B). { red. pose proof H4. 
  apply not_ColH in H4.
  destruct H4. split;auto. intros. assert(~Incid H' l). {
  intro. assert(ColH L' O' H'). { exists l. tauto. } tauto. }
  assert(~Incid B l). { intro.  apply BetH_1_1 in H16.
  destruct H16. assert(l1=l). { apply H17;tauto. }
  assert(l1=x). { apply H17;tauto. } rewrite H25 in H24.
  rewrite <- H24 in H22. tauto. } 
  pose proof (Point_Heteromeral_L l H' O' B H20 H22 H23 H16).
  auto. } pose proof (Heteromeral_S_ComPoint O' L' B K' H' H18 H7).
  assert(~ColH A O K). { intro. destruct H20. assert(l0=x). {
  apply H13;tauto. } apply BetH_1_1 in H12. destruct H12.
  assert(l0=x0). {apply H13;tauto. } rewrite H22 in H21.
  rewrite H21 in H12. assert(ColH H O K). { exists x;tauto. }
  tauto. } assert(~ColH L O A). { apply Heteromeral_S_notline in H14.
  destruct H14. n_ColH_P. }
  assert(~ColH B O' K'). { intro. destruct H22. assert(l1=x). {
  apply H17;tauto. } apply BetH_1_1 in H16. destruct H16.
  assert(l1=x0). {apply H17;tauto. } rewrite H24 in H23.
  rewrite H23 in H16. assert(ColH H' O' K'). { exists x;tauto. }
  tauto. } assert(~ColH L' O' B). { apply Heteromeral_S_notline in H18.
  destruct H18. n_ColH_P. }
  assert(CongaH H O L H' O' L'). { apply CongH_4_exc in H8. tauto. }
  assert(CongaH L O A L' O' B). { eapply Theorem14; eauto; n_ColH_P. }
  assert(CongaH A O K B O' K'). { eapply Theorem15_1; eauto. }
  apply BetH_1_3 in H12. apply BetH_1_3 in H16.
  pose proof (Theorem14 A O K H B O' K' H' H20 H22 H12 H16 H26).
  apply CongH_4_exc in H27; tauto.
Qed.


(* 定理16 *)
Theorem Theorem16 : forall H O K L H' O' K', ~ColH H' O' K' -> 
  CongaH H O K H' O' K' -> 
  InAngle_Point H O K L -> exists L', InAngle_Point H' O' K' L' /\
  CongaH H O L H' O' L' /\ CongaH K O L K' O' L'.
Proof.
  intros. pose proof H2. destruct H2 as [H2 H2A].
  assert(~ColH H O K) as H2'. {
  apply Ipsilateral_S_notline in H2 as []. n_ColH_P. }
  pose proof H2'. apply not_ColH in H2'.
  assert(O<>H). { destruct H2'. auto. }
  pose proof H0. apply not_ColH in H0.
  assert(O'<>H'). { destruct H0. auto. }
  pose proof(CongH_1 O H O' H' H5 H7) as [H'' []].
  assert(O<>K). { tauto. }
  assert(O'<>K'). { tauto. }
  pose proof(CongH_1 O K O' K' H10 H11) as [K'' []].
  apply exc_Ipsilateral_P in H8.
  apply exc_Ipsilateral_P in H12.
  assert(~ColH O' H'' K''). { 
  pose proof (unColH_Ipsilateral_P H' O' K' H'' K'' H6 H8 H12).
  n_ColH_P. }
  destruct H2' as [H2'].
  apply SamePoint_Ipsilateral_P in H2'.
  assert(K<>O). { auto. }
  apply SamePoint_Ipsilateral_P in H16.
  pose proof (CongH_4_CongaH H O K H' O' K' H K H'' K'' 
  H4 H6 H1 H2' H16 H8 H12).
  assert(CongtH O H K O' H'' K'').
  { apply Theorem12; auto. n_ColH_P. }
  assert(CongH H K H'' K'' /\ CongaH O H K O' H'' K'' 
  /\ CongaH O K H O' K'' H''). { red in H18. tauto. }
  destruct H19 as [H19[]]. 
  pose proof (joint_Inangle_Ray H O K H K L H3 H2' H16) as [I[]].
  pose proof H14 as H14''. apply not_ColH in H14 as [H14[]]. 
  pose proof (CongH_3_exists H I K H'' K'' H23 H25 H19) as [I'[]].
  destruct H27. exists I'. split.
  - eapply Seg_in_Angle'; eauto. 
  - destruct H3 as [].
    apply Ipsilateral_S_notline in H3 as [].
    assert(~ ColH H O I). { 
    apply (unColH_Ipsilateral_P H O L H I); auto. n_ColH_P. }
    assert(~ColH H'' O' I'). { intro. apply H14''.
    pose proof H26. apply BetH_1_1 in H33.
    apply BetH_diff12 in H26.
    apply (ColH_com H'' I' K'' O') in H26; ColH_P. }
    apply CongH_1_1 in H9 as [H9'[H9'']].
    pose proof H23 as H23'.
    apply BetH_Ipsilateral in H23.
    pose proof H26 as H26'. 
    apply BetH_Ipsilateral in H26.
    apply SamePoint_Ipsilateral_P in H5. 
    apply SamePoint_Ipsilateral_P in H14. 
    assert(CongaH O H I O' H'' I'). { 
    apply (CongH_4_CongaH O H K O' H'' K'' O I  O' I'); auto. } 
    assert(CongtH H O I H'' O' I'). 
    { apply Theorem12; auto. }
    assert(~ColH K O L). { 
    apply Ipsilateral_S_notline in H29 as []. n_ColH_P. } 
    pose proof(unColH_Ipsilateral_P K O L K I H35 H16 H22).
    assert(~ColH K'' O' I'). { intro. apply H32.
    pose proof H26'. apply BetH_1_1 in H38.
    apply BetH_diff23 in H26'.
    apply (ColH_com I' K'' H'' O') in H26'; ColH_P. }
    apply CongH_1_1 in H13 as [H13'[H13'']].
    apply CongH_1_1 in H28 as [H28'[H28'']].
    apply BetH_1_3 in H23'.
    apply BetH_Ipsilateral in H23'.  
    apply BetH_1_3 in H26'. apply BetH_Ipsilateral in H26'. 
    apply SamePoint_Ipsilateral_P in H10. 
    assert(CongaH O K I O' K'' I'). {
    apply (CongH_4_CongaH O K H O' K'' H'' O I O' I'); 
    auto; try n_ColH_P. apply SamePoint_Ipsilateral_P; auto. }
    assert(CongtH K O I K'' O' I'). { apply Theorem12; auto. }
    assert(CongaH H O I H'' O' I' /\ CongaH K O I K'' O' I') as [].
    { red in H39. red in H34. tauto. } 
    assert(I'<>O'). { apply not_ColH in H37. IST. } 
    apply SamePoint_Ipsilateral_P in H42. 
    apply exc_Ipsilateral_P in H22.
    apply exc_Ipsilateral_P in H8.
    apply exc_Ipsilateral_P in H12.
    split. apply (CongH_4_CongaH H O I H'' O' I'); auto. 
    apply (CongH_4_CongaH K O I K'' O' I'); auto.
Qed. 
  

(* 定理17 *)

Theorem Theorem17 : forall X Y Z1 Z2, Heteromeral_S X Y Z1 Z2 -> 
  CongH X Z1 X Z2 ->
  CongH Y Z1 Y Z2 -> CongaH X Y Z1 X Y Z2.
Proof.
  intros. apply CongH_1_1 in H0. destruct H0 as [H0'[H0 H0'']].
  destruct (classic(ColH Z1 X Z2)). 
  - assert(~ColH Z1 Y Z2). { intro. pose proof H as H'. 
    apply Heteromeral_S_differ in H.
    apply Incid_1 in H as [l[]]. destruct H2,H3. assert(l=x).
    { apply H4. tauto. } assert(l=x0). { apply H4. tauto. }
    rewrite H6 in H5. rewrite H5 in H3. red in H'. destruct H'.
    assert(Heteromeral_L Z1 Z2 x). { apply H8;tauto. }   
    red in H9. red in H9. tauto. }
    apply CongH_1_1 in H1. destruct H1 as [H1'[H1]].
    pose proof (Theorem11 Z1 Y Z2 H3 H1).
    pose proof (Heteromeral_S_ColH X Y Z1 Z2 H H2).
    pose proof H6. apply BetH_Ipsilateral in H6.
    apply BetH_1_3 in H7. apply BetH_Ipsilateral in H7.
    pose proof H as HA. apply Heteromeral_S_notline in HA.
    apply different_Heteromeral_S in H. destruct H as [H'[H[]]].
    apply SamePoint_Ipsilateral_P in H.
    apply SamePoint_Ipsilateral_P in H9.
    assert(~ColH Y Z1 Z2 /\ ~ColH Y Z2 Z1) as []. 
    { split; n_ColH_P. } 
    pose proof (CongH_4_CongaH Y Z1 Z2 Y Z2 Z1 Y X Y X
    H10 H11 H5 H H6 H9 H7).
    destruct HA. assert(~ColH Z1 Y X /\ ~ColH Z2 Y X) as []. 
    { split; n_ColH_P. } 
    pose proof (Theorem12 Z1 Y X Z2 Y X H15 H16 H4 H0'' H12).
    assert(CongaH Z1 Y X Z2 Y X ). { red in H17. tauto. }
    apply CongH_4_exc in H18. tauto.
  - destruct (classic(ColH Z1 Y Z2)).
    + pose proof (Theorem11 Z1 X Z2 H2 H0). apply exc_Heteromeral_S' in H.
      pose proof (Heteromeral_S_ColH Y X Z1 Z2 H H3).
      pose proof H5. apply BetH_Ipsilateral in H5.
      apply BetH_1_3 in H6. apply BetH_Ipsilateral in H6.
      pose proof H as HA. apply Heteromeral_S_notline in HA.
      apply different_Heteromeral_S in H. destruct H as [H'[H[]]].
      apply SamePoint_Ipsilateral_P in H.
      apply SamePoint_Ipsilateral_P in H8.
      assert(~ColH X Z1 Z2 /\ ~ColH X Z2 Z1) as []. 
      { split; n_ColH_P. } 
      pose proof (CongH_4_CongaH X Z1 Z2 X Z2 Z1 X Y X Y 
      H9 H10 H4 H H5 H8 H6).
      destruct HA. assert(~ColH Z1 X Y /\ ~ColH Z2 X Y) as []. 
      { split; n_ColH_P. }
      apply CongH_1_1 in H1 as [H1'[H1'']].
      pose proof (Theorem12 Z1 X Y Z2 X Y H14 H15 H0'' H1 H11).
      assert(CongaH Z1 Y X Z2 Y X ). { red in H16. tauto. }
      apply CongH_4_exc in H17. tauto.
    + pose proof (Theorem11 Z1 X Z2 H2 H0).
      apply CongH_1_1 in H1. destruct H1 as [H1'[H1]].
      pose proof (Theorem11 Z1 Y Z2 H3 H1). 
      pose proof H as HA. apply Hes_Cof in HA.
      assert(Cof Z1 Z2 X Y) as HB. { Cof_P. }
      assert(~ColH Z1 Z2 X). { n_ColH_P. }
      pose proof (Four_Point Z1 Z2 X Y HB H7).
      apply Heteromeral_S_notline in H as []. 
      assert(CongaH Z2 Z1 X Z1 Z2 X /\ CongaH Z2 Z1 Y Z1 Z2 Y) as H10'. 
      { apply CongH_4_exc in H4. apply CongH_4_exc in H6. tauto. } 
       destruct H8.
      * pose proof H8. apply exc_Ipsilateral_S' in H10. 
        destruct H10'. assert(CongaH X Z1 Y X Z2 Y).
        { eapply Theorem15_1; eauto; n_ColH_P. }
        assert(CongtH Z1 X Y Z2 X Y). { 
        apply Theorem12; auto; n_ColH_P. }
        assert(CongaH Z1 Y X Z2 Y X).
        { red in H14. tauto. }
        apply CongH_4_exc in H15. tauto.
      * destruct H8. destruct H3. ColH_P.
        pose proof H8. apply exc_Heteromeral_S' in H10.
        destruct H10'. assert (CongaH X Z1 Y X Z2 Y). 
        { eapply Theorem15_2; eauto; n_ColH_P. } 
        assert(CongtH Z1 X Y Z2 X Y). 
        { apply Theorem12; auto; n_ColH_P. } 
        assert(CongaH Z1 Y X Z2 Y X).
        { red in H14. tauto. } apply CongH_4_exc in H15. tauto.
Qed.

 (* 定理18 （三角形角形的合同定理三）若两个三角形ABC和A'B'C'的每对对应边合同，则这两个三角形就合同 *)
Theorem Theorem18 : forall A B C A' B' C', ~ColH A B C -> ~ColH A' B' C' ->
  CongH A B A' B' -> CongH A C A' C' -> 
  CongH B C B' C' -> CongtH A B C A' B' C'.
Proof.
  intros. pose proof (CongH_4_exists A B C C' A' B' H H0) as [P []].
  pose proof H0. apply not_ColH in H6 as [H6 [H6A H6B]].
  pose proof H0. apply Point_Heteromeral_S in H7. destruct H7.
  pose proof (Heteromeral_S_notline A' B' C' x H7) as [H8' ]. 
  pose proof (CongH_4_exists A B C x A' B' H H8) as [Q []].
  pose proof (Ipsilateral_Heteromeral_S A' B' x Q C' H9 H7).
  pose proof (Ipsilateral_Heteromeral_S A' B' C' P Q H4 H11).
  pose proof H. apply  not_ColH in H13 as [HA [HB HC]].
  pose proof H4. apply different_Ipsilateral_S in H13 as [H13[H14 H14']].
  pose proof H14. apply Incid_1 in H15 as [l [[]]]. 
  pose proof (CongH_1 B C B' P HC H14).
  destruct H18 as [C0 [H18 ]].
  pose proof H4. apply Ipsilateral_S_notline in H20 as [];auto.
  pose proof (CongH_4_CongaH2 A B C A' B' P C0 H H20 H5 H18).
  pose proof H9.
  apply different_Ipsilateral_S in H9 as [H9[H25 H25']]. pose proof H25.
  apply Incid_1 in H25 as [l0 [ []]]. 
  pose proof (CongH_1 B C B' Q HC H24).
  destruct H28 as [C'' [H28]]. 
  apply Ipsilateral_S_notline  in H23 as [];auto.
  pose proof (CongH_4_CongaH2 A B C A' B' Q C'' H H23 H10 H28).
  apply SamePoint_Ipsilateral_P in H6.
  apply exc_Ipsilateral_P in H18.
  pose proof (unColH_Ipsilateral_P A' B' P A' C0 H20 H6 H18).
  apply CongH_1_1 in H1 as [H1A [H1B]].
  assert(CongtH B A C B' A' C0). { apply Theorem12; auto; n_ColH_P. }
  assert(CongH A C A' C0). { red in H33. tauto. }
  apply exc_Ipsilateral_P in H28.
  pose proof (unColH_Ipsilateral_P A' B' Q A' C'' H23 H6 H28).
  assert(CongtH B A C B' A' C''). { apply Theorem12; auto; n_ColH_P. }
  assert(CongH A C A' C''). { red in H36. tauto. }
  apply not_ColH in H32. apply not_ColH in H35. 
  assert(CongH A' C'' A' C0). {
  apply (CongH_2_exc A C A' C''); auto; tauto. }
  assert(CongH B' C'' B' C0). {
  apply (CongH_2_exc B C B' C''); auto; tauto. }
  assert(CongH A' C'' A' C'). {
  apply (CongH_2_exc A C A' C''); auto; tauto. } 
  assert(CongH B' C'' B' C'). {
  apply (CongH_2_exc B C B' C''); auto; tauto. } 
  pose proof (Ipsilateral_P_Heteromeral_S A' B' P Q C0 C'' H12 H18 H28).
  apply exc_Heteromeral_S in H42.
  pose proof (Theorem17 A' B' C'' C0 H42 H38 H39).
  assert(C'<>B'). { auto. } 
  apply SamePoint_Ipsilateral_P in H44.
  pose proof (Ipsilateral_P_Heteromeral_S A' B' Q C' C'' C' H11 H28 H44).
  pose proof (Theorem17 A' B' C'' C' H45 H40 H41).
  pose proof (Ipsilateral_P_S A' B' P C0 H20 H18). 
  apply exc_Ipsilateral_S in H47; auto.
  apply exc_Ipsilateral_S in H4; auto. 
  assert(Ipsilateral_P C0 C' B'). {
  apply (CongH_4_unique A' B' C'' P A' B' C0 C'); auto. 
  destruct H36 as [?[]]. n_ColH_P. } 
  pose proof H48. destruct H49 as [?[?[]]].
  assert(B'<>C0). { auto. }
  pose proof (CongH_only B C B' C0 HC H53).
  apply SamePoint_Ipsilateral_P in H49. 
  destruct H54 as [C1 []].
  assert(C1=C0). { apply H55. tauto. }
  apply exc_Ipsilateral_P in H48.
  assert(C1=C'). { apply H55. tauto. }
  subst. apply exc_CongtH; auto.
Qed.

(* 定理19：若两个角都合同于第三个角，则这两个角互相合同 *)
Theorem Theorem19 : forall H O K H' O' K' H'' O'' K'', ~ColH H O K ->
  ~ColH H' O' K' -> ~ColH H'' O'' K'' -> CongaH H' O' K' H O K ->
  CongaH H'' O'' K'' H O K -> CongaH H' O' K' H'' O'' K''.
Proof.
  intros. pose proof H0. apply not_ColH in H5 as [H0A [H0B H0C]].
  pose proof H1. apply not_ColH in H5 as [H1A [H1B H1C]].
  pose proof H2. apply not_ColH in H5 as [H2A [H2B H2C]].
  assert (O<>H /\ O'<>H' /\ O''<>H''). { auto. }
  destruct H5 as [H5 [H5A H5B]].
  apply Incid_1 in H1A as [l [[H1A H1A']H1A'']].
  pose proof (CongH_1 O H O' H' H5 H5A).
  destruct H6 as [A' [H6A H6B]].
  apply Incid_1 in H2A as [l0 [[H2A H2A'] H2A'']]. 
  pose proof (CongH_1 O H O'' H'' H5 H5B).
  destruct H6 as [A'' [H6A' H6B']].
  pose proof H1C. apply Incid_1 in H6 as [x [[H6 H6'] H6'']].
  pose proof (CongH_1 O K O' K' H0C H1C). 
  destruct H7 as [B' [H7A H7B]].
  pose proof H2C. apply Incid_1 in H7 as [x0 [[H7 H7'] H7'']].
  pose proof (CongH_1 O K O'' K'' H0C H2C ). 
  destruct H8 as [B'' [H7A' H7B']].
  assert (O'<>A'). { red in H6A. destruct H6A. auto. }
  assert (O'<>B'). { red in H7A. destruct H7A. auto. }
  assert (O''<>A''). { red in H6A'. destruct H6A'. auto. }
  assert (O''<>B''). { red in H7A'. destruct H7A'. auto. }
  pose proof (CongH_symmetry O H O' A' H5 H8 H6B).
  pose proof (CongH_symmetry O K O' B' H0C H9 H7B).
  pose proof (CongH_symmetry O H O'' A'' H5 H10 H6B').
  pose proof (CongH_symmetry O K O'' B'' H0C H11 H7B').
  pose proof H6A as T. pose proof H7A as T'.
  apply exc_Ipsilateral_P in H6A.
  apply exc_Ipsilateral_P in H7A.
  pose proof (unColH_Ipsilateral_P H' O' K' A' B' H1 H6A H7A).
  pose proof H16.
  pose proof H6A' as S. pose proof H7A' as S'. 
  apply exc_Ipsilateral_P in H6A'.
  apply exc_Ipsilateral_P in H7A'.
  pose proof (unColH_Ipsilateral_P H'' O'' K'' A'' B'' H2 H6A' H7A').
  pose proof H17.
  pose proof (SamePoint_Ipsilateral_P H O H0A).
  assert (K<>O). { auto. }
  pose proof (SamePoint_Ipsilateral_P K O H21).
  assert(CongaH A' O' B' H O K). {
  apply (CongH_4_CongaH H' O' K' H O K); auto. }
  assert(CongaH A'' O'' B'' H O K). { 
  apply (CongH_4_CongaH H'' O'' K'' H O K); auto. }
  assert(CongtH O' A' B' O H K /\ CongtH O'' A'' B'' O H K ) as [].
  { split; apply Theorem12; auto; n_ColH_P. }
  assert (CongH A' B' H K). { red in H25. tauto. }
  assert (CongH A'' B'' H K). { red in H26. tauto. }
  pose proof (CongH_2 O' A' O'' A'' O H H12 H14). 
  pose proof (CongH_2 O' B' O'' B'' O K H13 H15).
  pose proof H18. apply not_ColH in H18.
  pose proof H19. apply not_ColH in H19. 
  assert(CongH A' B' A'' B''). {
  apply (CongH_2 A' B' A'' B'' H K ); auto; tauto. }  
  assert(CongtH O' A' B' O'' A'' B''). {
  apply Theorem18; auto; n_ColH_P. } 
  assert (CongaH A' O' B' A'' O'' B'' ). { red in H34. tauto. }
  apply (CongH_4_CongaH A' O' B' A'' O'' B''); auto. 
Qed.

 (* 角的合同有对称性 *)
Corollary CongaH_symmetry : forall A B C A' B' C', 
  ~ColH A B C -> ~ColH A' B' C' -> 
  CongaH A B C A' B' C' -> CongaH A' B' C' A B C.
Proof.
  intros. pose proof (CongH_4_self A' B' C' H0).
  eapply Theorem19; eauto. 
Qed.


(* 角的合同的传递性 *)
Corollary CongaH_trans : forall A B C A' B' C' A'' B'' C'', ~ColH A B C
  -> ~ColH A' B' C' -> ~ColH A'' B'' C'' -> CongaH A B C A' B' C' ->
  CongaH A' B' C' A'' B'' C'' -> CongaH A B C A'' B'' C''.
Proof.
  intros. apply CongaH_symmetry in H3; auto.
  apply (Theorem19 A' B' C'); auto. 
Qed.
 
(* 定理20 *)
Theorem Theorem20_1 : forall O H K L O' H' K' L', 
  ~ColH H O K -> ~ColH H O L -> ~ColH K O L -> 
  Ipsilateral_S O' H' K' L' -> Ipsilateral_S O H K L  -> 
  CongaH H O K H' O' K' -> CongaH H' O' L' H O L -> 
  InAngle_Point H' O' L' K' -> OutAngle_Point H O K L.
Proof.
  intros. assert(L<>O) as HLO. { apply not_ColH in H1 as [H1[]]. auto. }
  pose proof (Ips_Cof O H K L H4) as H4A.
  assert(Cof H O K L) as H4B. { Cof_P. }
  pose proof (Point_Angle H O K L H4B H0 HLO) as [].
  - pose proof H7 as HA.
    destruct HA as [HB HC]. 
    apply Ipsilateral_S_notline in HB as [HB' HB''].
    apply (Theorem16 H O K L H' O' K') in H5; auto.  
    destruct H5 as [L''[H5[]]].
    assert(~ColH H' O' L') as H1'. { 
    apply Ipsilateral_S_notline in H3 as []. n_ColH_P. }
    apply CongaH_symmetry in H6; auto.
    pose proof H5. destruct H5.
    apply exc_Ipsilateral_S in H5.
    apply exc_Ipsilateral_S' in H5.
    pose proof H3 as H3'.
    apply exc_Ipsilateral_S in H3.
    apply exc_Ipsilateral_S' in H3.
    apply Ipsilateral_S_notline in HC as [HC' HC''].
    assert(~ColH K' O' L'). { n_ColH_P. }
    apply (thAngle_In_Out O' K' L' H') in H13 as []; auto.
    + apply InAngle_not_Out in H7. tauto.
    + destruct H13. apply (Ray_InAngle H' O' K' L'' L') in H11; auto.
      apply InAngle_not_Out in H11. tauto. 
      apply (CongH_4_unique H O L K' H' O' L'' L'); auto. n_ColH_P.
    + n_ColH_P. 
  - destruct H8; auto. destruct H8; red in H8; tauto.
Qed.


Theorem Theorem20_2 : forall O H K L O' H' K' L',  
    ~ColH H' O' K' -> ~ColH H' O' L' -> ~ColH K' O' L'
   -> Ipsilateral_S O' H' K' L' -> Ipsilateral_S O H K L 
   -> CongaH H O K H' O' K' -> CongaH H' O' L' H O L ->
   OutAngle_Point H O K L -> InAngle_Point H' O' L' K'.
Proof.
  intros. assert(K'<>O') as HK'. { apply not_ColH in H2 as [H2]. auto. }
  pose proof (Ips_Cof O' H' K' L' H3) as H3A.
  assert(Cof H' O' L' K') as H3B. { red in H3A. destruct H3A. exists x;tauto. }
  pose proof (Point_Angle H' O' L' K' H3B H1 HK'). 
  destruct H8;auto. destruct H8.
  - pose proof (OutAngle_Ipsilateral_S_unColH H O K L H7 H4).
    pose proof (thAngle_In_Out O K L H H9 H4). destruct H10.
    apply OutAngle_not_In in H7. tauto.
    destruct H10 as [H10 H10'].
    assert(~ColH H O L) as HA. { apply Ipsilateral_S_notline in H4.
    destruct H4. n_ColH_P. }
    apply CongaH_symmetry in H6;auto.
    pose proof (Theorem16 H O L K H' O' L' H1 H6 H10).
    destruct H11 as [K''[H11]]. destruct H12.
    apply exc_Ipsilateral_S' in H3.
    red in H10. destruct H10.
    pose proof H11. destruct H11.
    apply exc_Ipsilateral_S' in H11. apply exc_Ipsilateral_S in H11.
    assert(~ColH H O K) as H14'. { apply Ipsilateral_S_notline in H10.
    destruct H10. n_ColH_P. } 
    pose proof (CongH_4_unique H O K L' H' O' K'' K' H14' H1 H11 H3 H12 H5).
    pose proof (Ray_InAngle H' O' L' K'' K' H15 H17).
    apply InAngle_not_Out in H18. tauto. 
  - destruct H8; red in H8. tauto. destruct H8 as [?[?[]]].
    destruct H2. ColH_P.
Qed.

(* 角HOK小于角H'O'L' *)
Definition leangle H O K H' O' L' := ~ColH H O K /\ ~ColH H' O' L' /\
  exists K', InAngle_Point H' O' L' K' /\ CongaH H O K H' O' K'.

(* 角HOK大于角H'O'L' *)
Definition grangle H O K H' O' L' := ~ColH H O K /\ ~ColH H' O' L' /\
  exists K', Ipsilateral_S O' H' L' K' /\ 
  OutAngle_Point H' O' L' K' /\  CongaH H O K H' O' K'.  

Lemma gr_unColH : forall A B C D A' B' C' D', OutAngle_Point A B C D
  -> Ipsilateral_S A B C D -> Ipsilateral_S A' B' C' D'
  -> CongaH A B C A' B' C' -> CongaH A B D A' B' D' ->
  ~ColH D' B' C'.
Proof.
  intros. intro.
  pose proof (Ipsilateral_S_P A' B' C' D' H1 H4).
  apply exc_Ipsilateral_P in H5.
  pose proof H0. apply Ipsilateral_S_notline in H6 as [].
  pose proof H1. apply Ipsilateral_S_notline in H8 as [].
  pose proof (CongH_4_CongaH2 A B C A' B' C' D' H6 H8 H2 H5 ).
  apply CongaH_symmetry in H10;auto. apply CongaH_symmetry in H3;auto.
  pose proof H7. apply SamePoint_Ipsilateral_S in H11. 
  pose proof (CongH_4_unique A' B' D' D A B C D H9 H7 H0 H11 H10 H3).
  apply exc_Ipsilateral_S' in H0. red in H12.
  pose proof (OutAngle_Ipsilateral_S_unColH A B C D H H0). tauto.
Qed.


  
Lemma Le_grangle : forall A B C A' B' C', leangle A B C A' B' C'
  -> grangle A' B' C' A B C.
Proof.
  intros. red in H. destruct H as [H'[]].
  destruct H0 as [K'[]].
  pose proof (CongH_4_exists A' B' C' C A B H H').
  destruct H2 as [K[]]. pose proof H2.
  apply Ipsilateral_S_notline in H4 as [H4 H''].
  pose proof H0. apply In_Outangle in H5.
  pose proof H0. red in H6. destruct H6.
  pose proof H6 as H6''.
  apply exc_Ipsilateral_S' in H6. apply exc_Ipsilateral_S in H6. 
  pose proof H2 as H2'. apply exc_Ipsilateral_S in H2. pose proof H6.
  apply Ipsilateral_S_notline in H8 as [].
  apply CongaH_symmetry in H1;auto. 
  pose proof (gr_unColH A' B' K' C' A B C K H5 H6 H2 H1 H3).
  assert(~ColH C B K). { n_ColH_P. }
  apply exc_Ipsilateral_S in H6''.
  apply exc_Ipsilateral_S' in H2. apply CongaH_symmetry in H1;auto. 
  pose proof (Theorem20_1 B A C K B' A' K' C' H' H4 H11 H6'' H2 H1 H3 H0).
  red. repeat(split;auto). exists K. tauto.
Qed. 

Lemma ge_leangle : forall A B C A' B' C', grangle A B C A' B' C'
  -> leangle A' B' C' A B C.
Proof.
  intros. red in H. destruct H as [H'[]].
  destruct H0 as [K'[H0'[]]].
  pose proof (CongH_4_exists A' B' C' C A B H H').
  destruct H2 as [K[]]. pose proof H2.
  apply Ipsilateral_S_notline in H4 as [H4 H''].
  apply exc_Ipsilateral_S' in H0'. 
  pose proof H0'. apply Ipsilateral_S_notline in H5 as [H0A H0B].
  pose proof H1 as H1'. apply CongaH_symmetry in H1;auto. 
  pose proof (gr_unColH A' B' C' K' A B K C H0 H0' H2 H3 H1).
  apply exc_Ipsilateral_S' in H0'. 
  apply exc_Ipsilateral_S' in H2.
  assert(~ColH K B C). { n_ColH_P. }
  pose proof (Theorem20_2 B' A' C' K' B A K C H4 H'' H6 H2 H0' H3 H1' H0).
  red. repeat(split;auto). exists K. tauto.
Qed. 

Lemma gr_notCongaH : forall A B C A' B' C',
  grangle A B C A' B' C' -> ~ CongaH A B C A' B' C'.
Proof. 
  intros. intro. red in H. destruct H as [H'[]].
  destruct H1 as [K'[H1[]]].
  apply exc_Ipsilateral_S' in H1. pose proof H1.
  apply Ipsilateral_S_notline in H4 as [].
  apply CongaH_symmetry in H0;auto. apply CongaH_symmetry in H3;auto.
  pose proof (Theorem19 A B C A' B' C' A' B' K' H' H H5 H0 H3). 
  pose proof H1 as H1'. apply exc_Ipsilateral_S in H1.
  pose proof (CongaH_Ipsilateral_P A' B' C' K' H1 H6).
  pose proof (OutAngle_Isp A' B' C' K' H2 H1').
  red in H7. apply exc_Heteromeral_S' in H8.
  apply Heteromeral_S_notline in H8. tauto.
Qed.

Lemma gr_not : forall A B C A' B' C',
  grangle A B C A' B' C' -> ~ grangle A' B' C' A B C.
Proof.
  intros. intro. red in H. destruct H as [HA[HB ]].
  destruct H as [K'[H[]]]. red in H0.
  destruct H0 as [HA'[HB' ]]. destruct H0 as [K''[H0[]]].
  assert(~ColH A' B' K'). { apply Ipsilateral_S_notline in H.
  destruct H. n_ColH_P. }
  pose proof (OutAngle_Ipsilateral_S_unColH A' B' C' K' H1 H).
  assert(~ColH K' B' C'). { n_ColH_P. }
  apply exc_Ipsilateral_S in H.
  pose proof (Theorem20_2 B A C K'' B' A' K' C' H5 HB H7 H H0 H2 H4 H3).
  apply InAngle_not_Out in H8. tauto.
Qed. 

Lemma gr_InAngle : forall A B C P, grangle A B C A B P
  -> Ipsilateral_S A B C P -> InAngle_Point A B C P.
Proof.
  intros. red in H. destruct H as [H[]].
  destruct H2 as [C'[H2[]]]. 
  pose proof (Out_InAngle A B P C' H3 H2).
  apply exc_Ipsilateral_S in H2. apply exc_Ipsilateral_S' in H2.
  pose proof (Ipsilateral_S_ComPoint A B C' C P H2 H0).
  pose proof (CongaH_Ipsilateral_P A B C C' H6 H4).
  apply exc_Ipsilateral_P in H7. apply not_ColH in H1 as [].
  apply SamePoint_Ipsilateral_P in H1.
  pose proof (Ipsilateral_P_InAngle A B C' A C P H5 H1 H7). auto.
Qed.

Lemma InAngle_gr : forall A B C P, InAngle_Point A B C P
  -> grangle A B C A B P.
Proof.
  intros. red. pose proof H.
  assert(~ColH A B C /\ ~ColH A B P).
  { destruct H. apply Ipsilateral_S_notline in H as [].
    split; n_ColH_P. } 
  destruct H1. repeat(split;auto). exists C.
  destruct H. apply exc_Ipsilateral_S in H. 
  apply In_Outangle in H0. apply CongH_4_self in H1.
  tauto.
Qed.


Lemma angle_com : forall A B C A' B' C', ~ColH A B C
  -> ~ColH A' B' C' -> (leangle A B C A' B' C' /\ 
  grangle A' B' C' A B C) \/ (CongaH A B C A' B' C') \/ 
  (grangle A B C A' B' C' /\ leangle A' B' C' A B C).
Proof.
  intros. pose proof (CongH_4_exists A B C C' A' B' H H0).
  destruct H1 as [I'[]]. assert(I'<>B') as HA. { 
  apply different_Ipsilateral_S in H1 as [H1[]]. auto. }
  pose proof (Ips_Cof  A' B' I' C' H1) as H1A.
  assert(Cof A' B' C' I') as H1B. { red in H1A.
  destruct H1A. exists x;tauto. }
  pose proof (Point_Angle A' B' C' I' H1B H0 HA).
  destruct H3.
  - left. split.
    + red. repeat(split;auto). exists I';tauto.
    + pose proof (CongH_4_exists A' B' C' C A B H0 H).
      destruct H4 as [I[]]. pose proof H1.
      apply Ipsilateral_S_notline in H6 as [H6'].
      pose proof H4. apply Ipsilateral_S_notline in H4 as [H4'].
      assert(~ ColH C B I). { intro. 
      pose proof (Ipsilateral_S_P A B I C H7 H8).
      apply exc_Ipsilateral_P in H9.
      pose proof (CongH_4_CongaH2 A' B' C' A B I C H0 H4' H5 H9). 
      apply CongaH_symmetry in H10;auto. 
      pose proof (SamePoint_Ipsilateral_S A' B' C' H0).
      pose proof (CongH_4_unique A B C C' A' B' C' I' H H0 H11 H1 H10 H2).
      apply exc_Ipsilateral_P in H12.
      pose proof (Ray_InAngle A' B' C' I' C' H3 H12).
      red in H13. destruct H13. apply different_Ipsilateral_S in H14.
      tauto. } apply exc_Ipsilateral_S' in H1.
      apply exc_Ipsilateral_S' in H7.  apply exc_Ipsilateral_S in H7. 
      pose proof (Theorem20_1 B A C I B' A' I' C' H H4' H8 H1 H7 H2 H5 H3).
      red. repeat(split;auto). exists I. tauto.
  - destruct H3. 
    + right. right. split.
      * red. repeat(split;auto). exists I'. apply exc_Ipsilateral_S' in H1.
        apply exc_Ipsilateral_S in H1. tauto.
      * red. repeat(split;auto). 
        pose proof (CongH_4_exists A' B' C' C A B H0 H).
        destruct H4 as [I[]]. pose proof H1.
        apply Ipsilateral_S_notline in H6 as [H6'].
        pose proof H1 as H1'. 
        apply exc_Ipsilateral_S' in H1.  apply exc_Ipsilateral_S in H1. 
        pose proof (OutAngle_Ipsilateral_S_unColH A' B' C' I' H3 H1) as HB.
        pose proof H4. apply Ipsilateral_S_notline in H4.
        destruct H4. assert(~ColH C B I). { intro.
        pose proof (Ipsilateral_S_P A B I C H7 H9).
        apply exc_Ipsilateral_P in H10.
        pose proof (CongH_4_CongaH2 A' B' C' A B I C H0 H4 H5 H10).
        apply CongaH_symmetry in H11;auto. pose proof H0. 
        apply SamePoint_Ipsilateral_S in H12.
        pose proof (CongH_4_unique A B C C' A' B' C' I' H H0 H12 H1' H11 H2).
        red in H13. tauto. } assert(~ColH I B C). 
        { n_ColH_P. }
        apply exc_Ipsilateral_S' in H7. 
        pose proof (Theorem20_2 B' A' C' I' B A I C H4
        H H10 H7 H1 H5 H2 H3 ). exists I. tauto. 
    + apply Ipsilateral_S_notline in H1. destruct H3. red in H3. tauto.
      destruct H1. pose proof (CongH_4_CongaH2 A B C A' B' 
      I' C' H H1 H2 H3). auto.
Qed. 
      
Lemma Theorem20_v : forall O H K L O' H' K' L', ~ColH H O K 
   -> ~ColH H O L -> 
   ~ColH H' O' K' -> ~ColH H' O' L'
   -> Ipsilateral_S O' H' K' L' -> Ipsilateral_S O H K L  -> 
   CongaH H O K H' O' K' -> CongaH H O L H' O' L' 
   -> InAngle_Point H' O' L' K' -> InAngle_Point H O L K.
Proof.
  intros. apply CongaH_symmetry in H7;auto.
  pose proof (Theorem16 H' O' L' K' H O L H1 H7 H8).
  destruct H9 as [K''[H9[]]].
  apply CongaH_symmetry in H6;auto. apply exc_Ipsilateral_S' in H5.
  pose proof H9. red in H12.  destruct H12. 
  apply exc_Ipsilateral_S' in H12. apply exc_Ipsilateral_S in H12.
  pose proof (Ipsilateral_S_ComPoint H O K'' K L H12 H5).
  pose proof (SamePoint_Ipsilateral_S H O K H0).
  pose proof (CongH_4_unique H' O' K' K H O K K'' H2 H0 H15 H14 H6 H10).
  apply exc_Ipsilateral_P in H16.
  pose proof (Ray_InAngle H O L K'' K H9 H16). auto.
Qed.

    
Lemma Theorem20_v' : forall O H K L O' H' K' L', ~ColH H O K 
   -> ~ColH H O L -> 
    ~ColH H' O' K' -> ~ColH H' O' L' 
   -> Ipsilateral_S O' H' K' L' -> Ipsilateral_S O H K L  -> 
   CongaH H O K H' O' K' -> CongaH H O L H' O' L' 
   -> InAngle_Point H O L K -> InAngle_Point H' O' L' K'.
Proof.
  intros. apply CongaH_symmetry in H6;auto.
  apply CongaH_symmetry in H7;auto. 
  apply (Theorem20_v O' H' K' L' O H K L); auto. 
Qed.

Lemma Theorem20_v1 : forall O H K L O' H' K' L', 
  ~ColH H O K -> ~ColH H O L -> ~ColH K O L -> 
  Ipsilateral_S O' H' K' L' -> Ipsilateral_S O H K L  -> 
  CongaH H O K H' O' K' -> CongaH H O L H' O' L' -> 
  OutAngle_Point H' O' L' K' -> OutAngle_Point H O L K.
Proof.
  intros. pose proof H3 as H3'. apply exc_Ipsilateral_S in H3.
  pose proof (OutAngle_Ipsilateral_S_unColH H' O' L' K' H7 H3).
  assert(~ColH K' O' L'). { n_ColH_P. }
  pose proof (thAngle_In_Out O' K' L' H' H9 H3').
  destruct H10.
  - destruct H10. pose proof H2 as HA. pose proof H5 as HB.
    apply Ipsilateral_S_notline in H3'. destruct H3'.
    pose proof H4 as H4'. apply exc_Ipsilateral_S in H4.
    assert(InAngle_Point H O K L). {
    apply (Theorem20_v O H L K O' H' L' K'); auto; n_ColH_P. }
    pose proof (thAngle_In_Out O K L H HA H4').
    destruct H15. tauto. apply InAngle_not_Out in H14. tauto.
  - apply OutAngle_not_In in H7. tauto.
Qed. 

Lemma Theorem20_v1' : forall O H K L O' H' K' L', 
  ~ColH H' O' K' -> ~ColH H' O' L' -> ~ColH K' O' L'
   -> Ipsilateral_S O' H' K' L' -> Ipsilateral_S O H K L  -> 
   CongaH H O K H' O' K' -> CongaH H O L H' O' L' 
   -> OutAngle_Point H O L K -> OutAngle_Point H' O' L' K'.
Proof.
  intros.  pose proof H4 as H4'.
  apply Ipsilateral_S_notline in H4' as [HA HB].
  apply CongaH_symmetry in H5;auto. 
  apply CongaH_symmetry in H6;auto. 
  apply (Theorem20_v1 O' H' K' L' O H K L); auto.
  n_ColH_P. n_ColH_P.
Qed.


  
(* 角的大小关系的传递性 *)
Corollary angle_trans_1 : forall A B C A' B' C' A'' B'' C'', 
  ~ColH A'' B'' C'' -> grangle A B C A' B' C' -> 
  CongaH A' B' C' A'' B'' C'' -> grangle A B C A'' B'' C''.
Proof.
  intros. destruct H0 as [H0'[]].
  destruct H2 as [I[H2[]]]. pose proof H2.
  apply Ipsilateral_S_notline in H5 as [].
  pose proof (CongH_4_exists A' B' I C'' A'' B'') as [I'[]]; auto.
  n_ColH_P. pose proof H7.
  apply Ipsilateral_S_notline in H9 as [].
  pose proof H2 as H2'. apply exc_Ipsilateral_S' in H2.
  pose proof H7 as H7'. apply exc_Ipsilateral_S in H7. 
  pose proof (gr_unColH A' B' C' I A'' B'' C'' I' H3 H2 H7 H1 H8).
  apply exc_Ipsilateral_S' in H7'.
  apply exc_Ipsilateral_S in H2'.
  apply exc_Ipsilateral_S' in H7.
  repeat split; auto. exists I'.
  split; auto.
  split. apply (Theorem20_v1' B' A' I C'); auto.
  apply (Theorem19 A' B' I A B C A'' B'' I'); auto.
  n_ColH_P. apply CongaH_symmetry; auto. n_ColH_P. 
Qed.
  

Corollary angle_trans_2 : forall A B C A' B' C' A'' B'' C'', 
  ~ColH A B C -> CongaH A B C A' B' C' -> 
  grangle A' B' C' A'' B'' C'' -> 
  grangle A B C A'' B'' C''.
Proof.
  intros. destruct H1 as [H1' [H1]].
  destruct H2 as [I'[H2[]]].
  repeat(split; auto).
  exists I'. pose proof H2.
  apply Ipsilateral_S_notline in H5 as [].
  split; auto. split; auto.
  apply (Theorem19 A' B' C' A B C A'' B'' I'); auto.
  n_ColH_P. apply CongaH_symmetry; auto. n_ColH_P. 
Qed.

Corollary angle_trans_3 : forall A B C A' B' C' A'' B'' C'', 
  grangle A B C A' B' C' -> grangle A' B' C' A'' B'' C'' -> 
  grangle A B C A'' B'' C''.
Proof.
  intros. destruct H as [H' [H]].
  destruct H1 as [I[H1[]]].
  apply ge_leangle in H0.
  destruct H0 as [H0'[H0]]. destruct H4 as [I'[H4]].
  apply Out_InAngle in H2;auto.
  pose proof (InAngle_double I C' I' A' B' H4 H2).
  assert(~ColH A' B' I'). { destruct H4.
  apply Ipsilateral_S_notline in H4 as []. n_ColH_P. }
  assert(grangle A' B' I A' B' I').
  { red. assert(~ColH A' B' I). {
  apply Ipsilateral_S_notline in H1 as []. n_ColH_P. }
  repeat(split; auto).
  exists I. pose proof H6 as [].
  apply exc_Ipsilateral_S in H9.
  apply In_Outangle in H6.
  apply CongH_4_self in H8. tauto. }
  pose proof (angle_trans_2 A B C A' B' I A' B' I' H' H3 H8).
  apply CongaH_symmetry in H5; auto.
  apply (angle_trans_1 A B C A' B' I'); auto.
Qed.

Lemma gr_exc : forall A B C A' B' C', grangle A B C A' B' C'
   -> grangle A B C C' B' A'.
Proof.
  intros. pose proof H. destruct H as [H'[]]. 
  pose proof H. apply CongH_4_self in H.
  apply CongH_4_exc in H as [].
  apply (angle_trans_1 A B C A' B' C'); auto. n_ColH_P. 
Qed.

Lemma gr_exc' : forall A B C A' B' C', grangle A B C A' B' C'
   -> grangle C B A A' B' C'.
Proof.
  intros. pose proof H as [].
  apply (angle_trans_2 C B A A B C); auto.
  n_ColH_P. apply CongaH_exc'. n_ColH_P.
Qed.

Lemma gr_exc'' : forall A B C A' B' C', grangle A B C A' B' C'
   -> grangle C B A C' B' A'.
Proof.
  intros. apply gr_exc.
  apply gr_exc'. auto.
Qed. 

(* 线段的长短的比较 *)
Definition lelinese A B A' C' := A<>B /\ A'<>C' /\ exists B', CongH A B A' B' /\ BetH A' B' C'.
Definition grlinese A B A' C' := A<>B /\ A'<>C' /\ exists B', CongH A B A' B' /\ BetH A' C' B'.

Corollary Theorem20_seg : forall A B C A' B' C', Ipsilateral_P B' C' A'
    -> CongH A C A' C' -> CongH A B A' B'
  -> BetH A B C -> BetH A' B' C'.
Proof.
  intros. assert(A'<>C'). { destruct H as [H'[]]. auto. } 
  pose proof (CongH_3_exists A B C A' C' H2 H3 H0).
  destruct H4 as [I]. apply BetH_diff_P in H2 as [].
  pose proof (CongH_only A B A' C' H2 H3).
  destruct H6 as [I'[]]. assert(I'=B'). { apply H7. tauto. }
  destruct H4. pose proof H4. apply BetH_Ipsilateral in H4.
  apply exc_Ipsilateral_P in H4.
  assert(I'=I). { apply H7. tauto. } rewrite H11 in H8.
  rewrite <- H8. auto.
Qed.

Corollary Theorem20_seg' : forall A B C A' B' C', Ipsilateral_P B C A 
    -> CongH A C A' C' -> CongH A B A' B'
  -> BetH A' B' C' -> BetH A B C.
Proof.
  intros. pose proof H. red in H. destruct H as [H'[]]. 
  pose proof H2. apply BetH_diff_P in H5 as [H5'[]].
  apply CongH_symmetry in H0;auto. 
  apply CongH_symmetry in H1;auto.
  pose proof (Theorem20_seg A' B' C' A B C H3 H0 H1 H2). auto.
Qed.

 
(* 线段大小关系的传递性 *)
Corollary seg_trans_1 : forall A B C D E F, grlinese A B C D
  -> grlinese C D E F -> grlinese A B E F.
Proof.
  intros. red in H. destruct H as [H'[]].
  destruct H1 as [B'[]]. red in H0. destruct H0 as [H0'[]].
  destruct H3 as [D'[]]. pose proof H2. 
  apply BetH_diff_P in H2 as [H2'[]].
  pose proof H4. apply BetH_diff_P in H4 as [H4'[]].
  pose proof (CongH_1 C B' E D' H2 H4).
  destruct H9 as [B''[]].
  apply exc_Ipsilateral_P in H9.
  pose proof (Theorem20_seg C D B' E D' B'' H9 H10 H3 H5).
  pose proof (lem2_T5 E F D' B'' H7 H11).
  repeat(split;auto). exists B''. 
  apply BetH_diff_P in H11 as [H11'[]].
  pose proof (CongH_transitivity 
  A B C B' E B'' H' H2 H11 H1 H10). tauto.
Qed.

Corollary seg_trans_2 : forall A B C D E F, E<>F -> 
  grlinese A B C D -> CongH C D E F -> grlinese A B E F.
Proof.
  intros. red in H0. destruct H0 as [H0'[]].
  destruct H2 as [B'[]]. pose proof H3. 
  apply BetH_diff_P in H4 as [H4'[]].
  pose proof (CongH_1 C B' E F H4 H).
  destruct H6 as [B''[]].
  apply exc_Ipsilateral_P in H6.
  pose proof (Theorem20_seg C D B' E F B'' H6 H7 H1 H3).
  red. repeat(split;auto). exists B''. 
  pose proof H8 as H8'. apply BetH_diff_P in H8 as [H8''[]].
  pose proof (CongH_transitivity A B C B' E B'' H0' H4 H8 H2 H7).
  tauto.
Qed.

Corollary seg_trans_3 : forall A B C D E F, A<>B -> CongH A B C D
  -> grlinese C D E F -> grlinese A B E F.
Proof.
  intros. red in H1. destruct H1 as [H1'[]].
  destruct H2 as [D'[]]. pose proof H3.
  apply BetH_diff_P in H4 as [H4'[]]. 
  pose proof (CongH_transitivity A B C D E D' H H1' H4 H0 H2).
  red. repeat(split;auto). exists D';tauto.
Qed.

Corollary le_grseg : forall A B A' B', lelinese A B A' B'
  -> grlinese A' B' A B.
Proof.
  intros. red in H. destruct H as [H[]].
  destruct H1 as [B'0[]].
  red. repeat(split;auto). pose proof (CongH_1 A' B' A B H0 H).
  destruct H3 as [B0[]]. exists B0. pose proof H2.
  apply BetH_diff_P in H5 as [H5'[]]. 
  apply CongH_symmetry in H1;auto.
  apply exc_Ipsilateral_P in H3.
  pose proof (Theorem20_seg A' B'0 B' A B B0 H3 H4 H1 H2). tauto.
Qed.
  
Corollary gr_leseg : forall A B A' B', grlinese A B A' B'
  -> lelinese A' B' A B.
Proof.
  intros. destruct H as [H[]].
  destruct H1 as [B'0[]].
  repeat(split; auto).
  pose proof (CongH_1 A' B' A B H0 H).
  destruct H3 as [B0[]]. exists B0.
  pose proof H2.
  apply BetH_diff_P in H5 as [H5'[]].
  apply CongH_symmetry in H1; auto.
  split; auto.
  apply (Theorem20_seg A' B' B'0); auto. 
Qed.

Corollary seg_com : forall A B A' B', A<>B -> A'<>B'
  -> CongH A B A' B' \/ grlinese A B A' B' \/ lelinese A B A' B'.
Proof.
  intros. pose proof (CongH_1 A B A' B' H H0).
  destruct H1 as [C'[]]. destruct (classic(C'=B')).
  rewrite H3 in H2. auto. red in H1. destruct H1 as [H1'[H1''[]]].
  assert( BetH A' C' B' \/ BetH B' A' C' \/ BetH A' B' C').
  { apply Theorem4_1; auto. ColH_P. }
  destruct H5.
  - right. right. red. repeat(split; auto).
    exists C'. tauto.
  - destruct H5. apply BetH_1_3 in H5. tauto.
    right. left. red. repeat(split; auto).
    exists C'. tauto.
Qed. 

Corollary gr_notCongH : forall A B C D, grlinese A B C D -> ~CongH A B C D.
Proof.
  intros. intro. red in H. destruct H as [HA[HB]].
  destruct H as [P[]].
  pose proof (CongH_only A B C D HA HB).
  destruct H2 as [P'[]]. pose proof H1 as H1'.
  apply BetH_Ipsilateral in H1.
  assert(P'=P). { apply H3;auto. }
  assert(D<>C). { auto. }
  apply SamePoint_Ipsilateral_P in H5.
  assert(P'=D). { apply H3;auto. }
  rewrite H6 in H4. apply BetH_diff_P in H1'. tauto.
Qed. 


(* 定理21 所有直角都互相合同 *)
Theorem Theorem21 : forall A B C A' B' C' ,
  Right_angle A B C -> Right_angle A' B' C' -> CongaH A B C A' B' C'.
Proof.
  intros. destruct H. destruct H0.
  assert(~ColH C B A) as H'. 
  { n_ColH_P. }
   assert(~ColH C' B' A') as H0'. 
  { n_ColH_P. }
  assert(C<>B). { apply not_ColH in H as [H[]]. auto. }
  apply BetH_2 in H3 as [D].
  assert(C'<>B'). { apply not_ColH in H0 as [H0[]]. auto. }
  apply BetH_2 in H4 as [D']. pose proof H3.
  pose proof H4.
  apply H1 in H3. apply H2 in H4.
  pose proof (CongH_4_exists C' B' A' A C B H0' H').
  destruct H7 as [C''[]].  pose proof H7 as H7'. 
  apply Ipsilateral_S_notline in H7 as [].
  destruct (classic (ColH C'' B A)).
  assert(ColH A B C''). { ColH_P. }
  pose proof (Ipsilateral_S_P C B C'' A H7' H11).
  apply exc_Ipsilateral_P in H12. 
  pose proof (CongH_4_CongaH2 C' B' A' C B C'' A H0' H7 H8 H12).
  apply CongaH_symmetry in H13;auto. 
  apply CongH_4_exc in H13. tauto.
  pose proof (Point_Angle' C B A D C'' H' H5 H10 H7').
  pose proof (Theorem14 C' B' A' D' C B C'' D H0' H7 H6 H5 H8).
  apply CongH_4_exc in H12 as [H12'[H12'']]. 
  pose proof (BetH_unColH C' B' A' D' H0' H6).
  pose proof (BetH_unColH C B C'' D H7 H5). 
  apply CongaH_symmetry in H12;auto. 
  apply CongaH_symmetry in H8;auto.
  apply CongH_4_exc in H4 as [H4'[H4'']]. 
  pose proof (Theorem19 D' B' A' D B C'' C' B' A' H13 H14 H0' H12 H4).
  pose proof (Theorem19 C' B' A' D B C'' C B C'' H0' H14 H7 H15 H8).
  pose proof (BetH_unColH C B A D H' H5) as H''.
  destruct H11.
  - assert(leangle C B C'' C B A). { red. 
    repeat(split;auto).  exists C''. 
    pose proof (CongH_4_self C B C'' H7). tauto. }
    destruct H11 as [H11 H11']. apply exc_Ipsilateral_S in H7'. 
    pose proof (BetH_Ipsilateral_S' C B A C'' D H7' H5).
    pose proof (Out_InAngle D B A C'' H11' H18).
    assert(leangle D B A D B C''). { red.
    repeat(split;auto). exists A. 
    pose proof (CongH_4_self D B A H''). tauto. }
    apply Le_grangle in H20. apply Le_grangle in H17.
    apply CongaH_symmetry in H3;auto.
    apply CongH_4_exc in H3 as [H3'[H3'']].
    pose proof (angle_trans_1 D B C'' D B A C B A H' H20 H3).
    pose proof (angle_trans_3 D B C'' C B A C B C'' H21 H17).
    apply gr_notCongaH in H22. tauto. n_ColH_P. 
  - assert(grangle C B C'' C B A). 
    { repeat(split; auto). exists C''. 
    apply exc_Ipsilateral_S in H7'.
    apply exc_Ipsilateral_S' in H7'. 
    pose proof (CongH_4_self C B C'' H7). tauto. } 
    assert(grangle D B A D B C''). 
    { repeat(split; auto).
    exists A. destruct H11. pose proof H11.  
    destruct H19. apply exc_Ipsilateral_S in H19.
    pose proof (In_Outangle D B A C'' H11). 
    pose proof (CongH_4_self D B A H''). tauto. }
    apply CongH_4_exc in H3 as [H3'[H3'']].
    pose proof (angle_trans_1 C B C'' C B A D B A H'' H17 H3).
    pose proof (angle_trans_3 C B C'' D B A D B C'' H19 H18).
    apply gr_notCongaH in H20. apply CongaH_symmetry in H16;auto.
    tauto.
Qed.
  

Corollary Cor_Theorem21: forall A B C A' B' C', ~ColH A' B' C'
  -> CongaH A B C A' B' C'
  -> Right_angle A B C -> Right_angle A' B' C'.
Proof.
  intros. destruct H1. split; auto.
  intros. assert(C<>B). 
  { apply not_ColH in H1 as [H1[]]; auto. }
  apply BetH_2 in H4. destruct H4 as [C0].
  assert(~ColH C B A). { n_ColH_P. }
  assert(~ColH C' B' A'). { n_ColH_P. }
  pose proof H0. apply CongH_4_exc in H0 as [H0'[]].
  pose proof (Theorem14 C B A C0 C' B' A' C'0 H5 H6 H4 H3 H8).
  pose proof (BetH_unColH C B A C0 H5 H4).
  assert(~ColH A B C0). { n_ColH_P. }
  pose proof (BetH_unColH C' B' A' C'0 H6 H3).
  assert(~ColH A' B' C'0). { n_ColH_P. }
  apply H2 in H4. apply CongaH_symmetry in H9; auto.
  pose proof (Theorem19 A B C0 A' B' C'0 A B C H11 H13 H1 H9 H4).
  apply CongaH_symmetry in H7; auto.
  pose proof (Theorem19 A B C A' B' C' A' B' C'0 H1 H H13 H7 H14).
  auto.
Qed.

(* 定理22（外角定理） 在三角形中一个外角，大于其任一不相邻的内角 *)
Lemma lem_Theorem22 :  forall A B C D, ~ColH A B C -> BetH B A D
  -> ~CongaH C A D A C B.
Proof.
  intros. intro. pose proof H as HA. 
  apply not_ColH in H as [H'[]].
  assert(C <> B). { auto. } pose proof H0.
  apply BetH_diff_P in H4 as [H3'[H3'']].
  pose proof (CongH_1 C B A D H3 H4).
  destruct H5 as [D'[]]. pose proof (CongH_self A C H).
  apply CongH_1_1 in H7 as [H7'[]].
  assert(B<>A). { auto. }
  apply SamePoint_Ipsilateral_P in H9.
  pose proof H5 as H5'.
  apply exc_Ipsilateral_P in H5.
  pose proof (BetH_Ipsilateral_P B A D B D' H0 H9 H5).
  assert(~ ColH D' A C). 
  { eapply BetH_unColH; eauto. n_ColH_P. }
  assert(~ ColH D A C). 
  { apply (BetH_unColH B); eauto. n_ColH_P. }
  apply CongaH_symmetry in H1; try n_ColH_P.
  assert(CongaH A C B C A D'). { 
  eapply CongH_4_CongaH2; eauto; n_ColH_P. }
  assert(CongtH C A B A C D'). 
  { apply Theorem12; auto; n_ColH_P. }
  assert(CongaH C A B A C D' ). { red in H14. tauto. }
  pose proof (BetH_2 B C H2) as [C'].
  apply BetH_1_3 in H10.
  apply CongH_4_exc in H15 as [H16'[H16'']]. 
  assert (CongaH A C C' C A B). {
  apply (Theorem14 B C A C' D' A C B); auto.
  n_ColH_P. apply CongH_4_exc. auto. }
  apply CongaH_symmetry in H15; try n_ColH_P. 
  pose proof (BetH_unColH B C A C').
  assert(~ColH A C C'). { intro.
  apply H18; auto. n_ColH_P. ColH_P. }
  assert(CongaH A C C' A C D'). { 
  apply (Theorem19 C A B A C C'); auto; try
  n_ColH_P. apply CongH_4_exc. auto. }
  apply BetH_1_3 in H10. pose proof H10 as H10'.
  apply (BetH_Heteromeral_S A C B D') in H10.
  pose proof H16.
  apply (BetH_Heteromeral_S C A B C') in H16; try n_ColH_P.
  apply exc_Heteromeral_S' in H16. 
  pose proof (Heteromeral_S_ComPoint A C D' C' B H10 H16).
  pose proof (CongaH_Ipsilateral_P A C C' D' H22 H20).
  destruct H23 as [H23'[H23''[H23]]].
  apply BetH_1_1 in H21 as []. destruct H23.
  apply (line_eq C' C x0 x) in H23'; try tauto. subst.
  pose proof H10'. apply BetH_1_2 in H25.
  apply BetH_1_1 in H10' as [].
  apply (line_eq B D' x0 x) in H25; try tauto.
  subst. apply HA. exists x; tauto. n_ColH_P.
Qed.
 
   
Theorem Theorem22_1 : forall A B C D, ~ColH A B C -> BetH B A D
  -> grangle C A D A C B .
Proof.
  intros. assert(~ColH B A C /\ ~ColH A C B).
  { split; n_ColH_P. } destruct H1 as [H1 H1'].
  pose proof (BetH_unColH B A C D H1 H0).
  assert(~ColH C A D). { n_ColH_P. }
  pose proof (angle_com C A D A C B H3 H1').
  destruct H4.
  - destruct H4. 
    pose proof (CongH_4_exists C A D B A C H3 H1').
    destruct H6 as [P[]]. pose proof H6. 
    apply Ipsilateral_S_notline in H6 as [].
    pose proof (angle_trans_1 A C B C A D A C P H6 H5 H7).
    apply exc_Ipsilateral_S in H8. 
    pose proof (gr_InAngle A C B P H10 H8).
    pose proof H. apply not_ColH in H12 as [H12'[]]. 
    apply SamePoint_Ipsilateral_P in H12. 
    apply SamePoint_Ipsilateral_P in H13.
    pose proof (joint_Inangle_Ray A C B A B P H11 H12 H13).
    destruct H14 as [B'[]]. apply BetH_1_3 in H15.
    pose proof (lem2_T5 B B' A D H15 H0) as [].
    pose proof H16 as H16'. apply BetH_1_3 in H16.
    pose proof (BetH_unColH D A C B' H2 H16).
    assert(~ ColH A B' C ). 
    { n_ColH_P. }
    pose proof (lem_Theorem22 A B' C D H19 H16'). 
    apply exc_Ipsilateral_P in H14.
    pose proof (CongH_4_CongaH2 C A D A C P B' H3 H6 H7 H14). tauto.
  - destruct H4. pose proof (lem_Theorem22 A B C D H H0). tauto. tauto.
Qed.
    
Theorem Theorem22_2 : forall A B C D, ~ColH A B C -> BetH B A D
  -> grangle C A D A B C.
Proof.
  intros. assert(C<>A). { apply not_ColH in H as [H[]].
  auto. } pose proof (BetH_2 C A H1).
  destruct H2 as [C'].
  assert(~ColH A C B /\ ~ColH B A C) as []. { split; n_ColH_P. }
  pose proof (Theorem22_1 A C B C' H3 H2).
  pose proof (BetH_unColH B A C D H4 H0).
  assert(~ColH C A D). { n_ColH_P. } 
  assert( Heteromeral_P C C' A /\ Heteromeral_P D B A ).
  { split. red. auto. red. apply BetH_1_3. auto. }
  destruct H8. pose proof (Cor1_Theorem14 C A D C' B H7 H8 H9).
  assert(~ ColH C' A B). {
  apply (BetH_unColH C); auto. n_ColH_P. } 
  assert(~ColH B A C'). { n_ColH_P. }
  apply CongaH_symmetry in H10; auto. 
  apply (angle_trans_2 C A D B A C'); auto.
Qed.

(* 定理23 在三角形中，长边所对的角大于短边所对的角 *)
Theorem Theorem23 : forall A B C, ~ColH A B C -> lelinese A B A C
  -> grangle A B C A C B.
Proof.
  intros. red in H0. destruct H0 as [H0'[H0'']].
  destruct H0 as [B'[]]. pose proof H1. 
  apply BetH_Ipsilateral in H2. assert(B<>A). { auto. }
  apply SamePoint_Ipsilateral_P in H3. pose proof H as HA.
  assert(~ ColH B A B'). {
  eapply unColH_Ipsilateral_P; eauto. n_ColH_P. }
  apply CongH_1_1 in H0 as [H0[]].
  pose proof (Theorem11 B A B' H4 H5).
  apply BetH_1_3 in H1. pose proof H1.
  apply BetH_Ipsilateral in H8.
  assert(B<>C). { apply not_ColH in H. tauto. }
  apply SamePoint_Ipsilateral_P in H9.
  assert(~ ColH B' C B). {
  eapply unColH_Ipsilateral_P; eauto. n_ColH_P. } 
  pose proof (Theorem22_2 B' C B A H10).
  apply CongH_4_exc in H7 as [].
  assert(grangle A B B' B' C B). {
  apply (angle_trans_2 A B B' B B' A); auto. n_ColH_P. }
  assert(InAngle_Point A B C B'). {  split; 
  apply Ipsilateral_P_S; auto; n_ColH_P. }
  assert(leangle A B B' A B C). { repeat(split; auto).
  n_ColH_P. exists B'. split; auto.
  apply CongH_4_self. n_ColH_P. }
  apply Le_grangle in H15. 
  apply (angle_trans_1 A B C B' C B); auto. n_ColH_P.
  apply (angle_trans_3 A B C A B B'); auto. 
  apply (CongH_4_CongaH1 B' C B A B); auto.
  apply exc_Ipsilateral_P; auto.
Qed.

Lemma Ipsilateral_P_B: forall A B C, 
  B<>C -> Ipsilateral_P B C A -> 
  BetH B C A \/ BetH C B A.
Proof.
  intros. apply Ipsilateral_P_SA in H0; tauto.
Qed.

Corollary Cor_Theorem23 : forall A B C, ~ColH A B C ->
   grangle A B C A C B -> lelinese A B A C.
Proof.
  intros. pose proof H. 
  apply not_ColH in H1 as [H1A[H1B]].
  assert(B<>A). { auto. } 
  pose proof (CongH_1 B A A C H2 H1B).
  destruct H3 as [B'[]]. 
  assert(B'<>C). { intro. subst. 
  apply (Theorem11 B A C) in H4. 
  apply gr_notCongaH in H0. tauto. n_ColH_P. }  
  destruct (Ipsilateral_P_B A B' C H5 H3) as [].
  - destruct H3 as [H3A[H3B[]]].
    assert(~ ColH A B' B /\ ~ ColH C B' B) as [].
    { eapply ColH_n_ColH; eauto. n_ColH_P. ColH_P. }
    pose proof H4.
    apply Theorem11 in H10. 
    apply (Theorem22_2 C B' B A) in H9; auto.
    pose proof H9. destruct H9 as [H9[]].
    pose proof H6. apply BetH_Ipsilateral in H14.
    assert(CongaH B B' C B B' A). {
    eapply CongH_4_CongaH2; eauto; try n_ColH_P.
    apply CongH_4_self. n_ColH_P. }
    assert(CongaH C B' B A B' B). {
    apply CongH_4_exc in H15. tauto. }
    assert(grangle B C A A B' B). {
    eapply angle_trans_1; eauto. }
    assert(grangle B C A A B B'). {
    apply (angle_trans_1 B C A A B' B); auto.
    n_ColH_P. apply CongaH_symmetry; auto. n_ColH_P. }
    apply SamePoint_Ipsilateral_P in H1A. 
    assert(B'<>B). { apply not_ColH in H8. tauto. }
    apply SamePoint_Ipsilateral_P in H19.
    apply BetH_1_3 in H6.
    assert(InAngle_Point A B B' C). {
    eapply Seg_in_Angle'; eauto. n_ColH_P. }
    apply InAngle_gr in H20. 
    pose proof (angle_trans_3 B C A A B B' A B C H18 H20).
    apply gr_exc in H0. apply gr_not in H21. tauto. n_ColH_P.
  - repeat(split; auto). exists B'.
    apply CongH_1_1 in H4. apply BetH_1_3 in H6. tauto.
Qed.
   

(* 定理24 若三角形有两角合同，则有两边合同 *)
Theorem Theorem24 : forall A B C, ~ColH A B C -> CongaH A B C A C B
  -> CongH A B A C.
Proof.
  intros. pose proof H. 
  apply not_ColH in H1 as [H1[]].
  pose proof (seg_com A B A C H1 H2) as []; auto.
  destruct H4.
  - pose proof H4. apply gr_leseg in H4.
    assert(~ColH A C B). { n_ColH_P. }
    pose proof (Theorem23 A C B H6 H4). apply gr_notCongaH in H7.
    apply CongaH_symmetry in H0;auto. tauto.
  - pose proof (Theorem23 A B C H H4). apply gr_notCongaH in H5.
    tauto.
Qed.

(* 定理25  *)
Lemma lem_Theorem25: forall A B C A' B' C', ~ColH A B C -> ~ColH A' B' C'
  -> CongH A B A' B' -> CongaH B A C B' A' C' 
  -> CongaH A C B A' C' B' -> leangle A B C A' B' C' 
  -> grangle A' B' C' A B C -> False.
Proof.
  intros. destruct H4 as [H4'[H4'']].
  destruct H4 as [C''[]].
  apply not_ColH in H4'' as [HA[HB ]].
  pose proof HA as HA'.
  apply SamePoint_Ipsilateral_P in HA.
  assert(C'<>B'). { auto. }
  apply SamePoint_Ipsilateral_P in H8.  
  pose proof (joint_Inangle_Ray A' B' C' A' C' C'' H4 HA H8).
  destruct H9 as [D'[]]. pose proof H10.
  apply BetH_1_1 in H10.
  pose proof H11. apply BetH_diff_P in H11 as [H11[]]. 
  assert(C'<>D'). { auto. }
  assert(~ ColH A' D' B' /\ ~ ColH C' D' B') as [].
  { eapply ColH_n_ColH; eauto. n_ColH_P. ColH_P. } 
  apply CongH_symmetry in H1;auto.
  assert(~ ColH A' B' C''). { destruct H4.
  apply Ipsilateral_S_notline in H4 as []. n_ColH_P. }
  pose proof (CongH_4_CongaH1 A' B' C'' A' D' H18 HA H9).
  apply CongaH_symmetry in H19; auto.
  assert(CongaH A' B' D' A B C). { 
  eapply Theorem19; eauto. n_ColH_P. }  
  pose proof H12. apply BetH_Ipsilateral in H21.
  apply exc_Ipsilateral_P in H21.
  assert(CongaH B A C B' A' D'). {
  eapply CongH_4_CongaH2; eauto; n_ColH_P. } 
  apply CongaH_symmetry in H22; auto; try n_ColH_P.
  apply CongaH_symmetry in H3; auto; try n_ColH_P.
  assert(CongtH A' B' D' A B C). {
  apply Theorem13; auto. n_ColH_P. } 
  assert(CongaH A' D' B' A C B). { red in H23. tauto. }
  assert(CongaH A' D' B' A' C' B'). {
  apply (Theorem19 A C B); auto; n_ColH_P. } 
  apply BetH_1_3 in H12. pose proof H12.
  apply (Theorem22_2 D' C' B') in H12; auto; try n_ColH_P.
  apply BetH_Ipsilateral in H26.
  apply exc_Ipsilateral_P in H26.
  apply SamePoint_Ipsilateral_P in H7.
  assert(CongaH D' C' B' A' C' B'). {
  apply CongH_4_CongaH1; auto. n_ColH_P. } 
  assert(grangle B' D' A' A' C' B'). {
  eapply angle_trans_1; eauto. n_ColH_P. } 
  apply gr_notCongaH in H28. 
  apply CongH_4_exc in H25. tauto.
  n_ColH_P. apply not_ColH in H; tauto.
Qed.
    
Theorem Theorem25 : forall A B C A' B' C', ~ColH A B C -> ~ColH A' B' C'
  -> CongH A B A' B' -> CongaH B A C B' A' C' 
  -> CongaH A C B A' C' B' -> CongtH A B C A' B' C'.
Proof.
  intros. pose proof (angle_com A B C A' B' C' H H0) as [];
  destruct H4.
  - pose proof (lem_Theorem25 A B C A' B' C' H H0 H1 H2 H3 H4 H5). 
    tauto.
  - apply Theorem13; auto.  
  - destruct H4. pose proof H.
    apply not_ColH in H6 as [].
    pose proof H0. apply not_ColH in H8 as [].
    apply CongH_symmetry in H1; auto.
    apply CongaH_symmetry in H2; auto; try n_ColH_P.
    apply CongaH_symmetry in H3; auto; try n_ColH_P.
    pose proof (lem_Theorem25 A' B' C' A B C H0 H H1 H2 H3 H5 H4).
    destruct H10.
Qed.


(* 定理26 每一线段都能二等分 *)

Theorem Theorem26 : forall A B, A<>B -> exists C, MidPoint C A B.
Proof.
  intros. apply exists_unColH in H. destruct H as [C].
  pose proof (Point_Heteromeral_S A B C H).
  destruct H0 as [P]. pose proof H0.
  apply Heteromeral_S_notline in H1 as [].
  pose proof (CongH_4_exists C A B P A B) as [P'[]]; try n_ColH_P.
  apply not_ColH in H1 as [H1[]]. 
  pose proof H3.
  apply different_Ipsilateral_S in H7 as [H7'[]].
  apply (CongH_1 A C B P') in H7 as [D[]]; auto.
  pose proof H3. apply Ipsilateral_S_notline in H10 as []. 
  assert(CongaH C A B A B D). {
  apply (CongH_4_CongaH2 C A B A B P'); auto. n_ColH_P. } 
  apply exc_Ipsilateral_P in H7. assert(P<>B). 
  { destruct H8. auto. } apply SamePoint_Ipsilateral_P in H13.
  pose proof (Ipsilateral_P_Ipsilateral_S A B P' P D P H3 H7 H13).
  pose proof (Ipsilateral_Heteromeral_S A B P D C H14 H0). 
  destruct H15 as []. 
  apply Incid_1 in H15 as [l[]].
  assert(Heteromeral_L D C l).
  { apply H16; tauto. } 
  destruct H18 as [H18A[H18B[E[]]]]. 
  pose proof H14 as H14'. 
  apply Ipsilateral_S_notline in H14' as [].
  destruct (classic (A=E)). subst E. 
  assert(~ColH A D B). { n_ColH_P. }
  pose proof (Theorem22_1 A D B C H22 H19). 
  apply gr_notCongaH in H23.
  apply CongH_4_exc in H12. tauto.
  destruct (classic (B=E)). subst E. 
  apply BetH_1_3 in H19.
  apply (Theorem22_1 B C A D) in H19; try n_ColH_P. 
  apply gr_notCongaH in H19. 
  apply CongaH_symmetry in H12; auto.
  apply CongH_4_exc in H12. 
  tauto. n_ColH_P. assert(ColH A B E). { exists l; tauto. } 
  assert( BetH A E B \/ BetH B A E \/ BetH A B E). {
  apply Theorem4_1; auto. }
  pose proof (ColH_n_ColH A B D E H22 H23 H20 H24) as [].
  pose proof (ColH_n_ColH A B C E H22 H23 H H24) as [].
  destruct H25.
  - assert(Heteromeral_P D C E /\ Heteromeral_P B A E).
    { split ;red ; auto. apply BetH_1_3. auto. }
    destruct H30. pose proof (Cor1_Theorem14 B E D A C H27 H31 H30).
    assert(C<>A). { auto. }
    apply SamePoint_Ipsilateral_P in H33. 
    pose proof H25. apply BetH_Ipsilateral in H34.
    pose proof H25 as H25'.
    apply BetH_1_3 in H25. apply BetH_Ipsilateral in H25.
    destruct H7 as [H7'' [H7]].
    apply SamePoint_Ipsilateral_P in H7.
    assert(CongaH C A E E B D). { 
    apply (CongH_4_CongaH C A B A B D); auto. n_ColH_P. }
    apply CongH_4_exc in H36 as []. 
    apply CongH_4_exc in H32 as [H32'[]].
    assert(CongtH A C E B D E). {
    apply Theorem25; auto; n_ColH_P. } 
    exists E. red. split; auto. red in H39. tauto.
  - destruct H25.
    * apply (Theorem22_1 E D B C) in H19; try n_ColH_P. 
      apply BetH_1_3 in H25.
      pose proof (Theorem22_2 A E C B H28 H25).
      pose proof H25. apply BetH_Ipsilateral in H31. 
      apply exc_Ipsilateral_P in H31.
      assert(C<>E). { apply not_ColH in H28 as [?[]]. 
      auto. } apply SamePoint_Ipsilateral_P in H32.
      pose proof (CongH_4_CongaH1 A E C B C H28 H31 H32).
      pose proof (angle_trans_1 C A B A E C B E C H29 H30 H33).
      apply CongH_4_exc in H12 as [].
      assert(~ColH D B A). { n_ColH_P. }
      apply BetH_1_3 in H25. apply BetH_Ipsilateral in H25.
      assert(CongaH C A B D B E). { 
      eapply CongH_4_CongaH2; eauto. n_ColH_P. } 
      apply CongaH_symmetry in H37; auto.
      assert(grangle D B E B E C). { 
      eapply angle_trans_2; eauto. n_ColH_P. } 
      apply gr_not in H38. apply gr_exc in H19. tauto. 
      n_ColH_P. n_ColH_P.
    * apply BetH_1_3 in H25.
      pose proof (Theorem22_2 B E D A H27 H25).
      apply BetH_1_3 in H19.
      assert(grangle A E D E A C). {
      apply Theorem22_1; auto. n_ColH_P. } 
      pose proof H25. apply BetH_Ipsilateral in H32. 
      apply exc_Ipsilateral_P in H32. assert(D<>E). 
      { apply not_ColH in H26 as [H26[]]. auto. }
      apply SamePoint_Ipsilateral_P in H33.
      pose proof (CongH_4_CongaH1 B E D A D H27 H32 H33).
      pose proof (angle_trans_2 B E D A E D E A C H27 H34 H31).
      pose proof (angle_trans_3 D B A B E D E A C H30 H35).
      assert(C<>A). { auto. }
      apply SamePoint_Ipsilateral_P in H37. 
      apply BetH_1_3 in H25. apply BetH_Ipsilateral in H25.
      assert(CongaH E A C B A C). { 
      apply CongH_4_CongaH1; auto. n_ColH_P. } 
      apply CongH_4_exc in H12 as [H12A[H12B]].
      apply CongaH_symmetry in H12B; auto.
      assert(CongaH A B D E A C). {
      apply (Theorem19 B A C); auto; n_ColH_P. } 
      apply CongH_4_exc in H39 as [H40'[]].
      apply gr_notCongaH in H36. tauto. n_ColH_P.
Qed.


(*  每一角都能二等分   *)   
Corollary angle_half : forall A B C, ~ColH A B C ->
  exists D, InAngle_Point A B C D /\ CongaH A B D C B D.
Proof.
  intros. pose proof H. apply not_ColH in H0 as [H0[]].
  pose proof (CongH_1 A B B C H0 H2).
  destruct H3 as [A'[]]. assert(A<>A'). { intro. 
  rewrite <- H5 in H3. red in H3. tauto. }
  pose proof (Theorem26 A A' H5). destruct H6 as [D[]].
  apply SamePoint_Ipsilateral_P in H0.
  apply exc_Ipsilateral_P in H3.
  exists D. pose proof (Seg_in_Angle' A B C A A' D H H0 H3 H6).
  pose proof (unColH_Ipsilateral_P A B C A A' H H0 H3).
  pose proof H6. apply BetH_diff_P in H10 as [H10[]].
  assert(A'<>D). { auto. } 
  assert(ColH A A' D). { apply BetH_1_1 in H6. ColH_P. }
  pose proof (ColH_n_ColH A A' B D H10 H13) as []; auto.
  n_ColH_P.
  apply CongH_1_1 in H4 as [H4]. 
  assert(B<>D). { apply not_ColH in H15. IST. } 
  pose proof (CongH_self B D H18) .
  assert(CongtH A B D A' B D). {
  apply Theorem18; auto; n_ColH_P. } 
  assert(CongaH A B D A' B D). { red in H20. tauto. }
  apply CongH_4_exc in H21 as [].  
  split; auto.
  assert(CongaH A B D D B C). {
  eapply CongH_4_CongaH2; eauto; n_ColH_P. } 
  apply CongH_4_exc in H23. tauto.
Qed.




