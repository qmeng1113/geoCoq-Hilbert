Require Export Theorem28.
Require Export Theorem10.
Require Import micromega.Lia.
Require Export Coq.Lists.List. 

Import ListNotations. 


Corollary Cof_2 : forall A B C, Cof A A B C.
Proof.
  intros. destruct (classic (ColH A B C)).
  - destruct H as [l].
    pose proof (l_existsf l) as [f].
    exists f. repeat split; apply H0; tauto.
  - apply Incid_4_1 in H as [f[]].
    exists f; tauto. 
Qed.  

Corollary Cof_13 : forall A B C, Cof A B A C.
Proof.
  intros. pose proof (Cof_2 A B C). Cof_P.
Qed.

Corollary Cof_14 : forall A B C, Cof A B C A.
Proof.
  intros. pose proof (Cof_2 A B C). Cof_P.
Qed.

Corollary Cof_23 : forall A B C, Cof B A A C.
Proof.
  intros. pose proof (Cof_2 A B C). Cof_P.
Qed.

Corollary Cof_24 : forall A B C, Cof B A C A.
Proof.
  intros. pose proof (Cof_2 A B C). Cof_P.
Qed.

Corollary Cof_34 : forall A B C, Cof B C A A.
Proof.
  intros. pose proof (Cof_2 A B C). Cof_P.
Qed.

Lemma ColH_cof : forall A B C D, ColH B C D -> Cof A B C D.
Proof.
  intros. destruct H as [l].
  pose proof (f_exists l A) as [f[]].
  exists f. repeat split; auto; apply H1; tauto.
Qed.




(* Lemma Cof_ConHg' : forall L1 L2 m0 m1 m2 m3, (forall n m, n<>m 
  -> n < length L1 -> m < length L1 -> (nth n L1 dP) <> (nth m L1 dP)) 
  -> (forall n m, n<>m -> n < length L2 -> m < length L2 
  -> (nth n L2 dP) <> (nth m L2 dP)) -> m0 <> m1 -> m0<>m2 
  -> m1<>m2 -> m3 <> m0 -> m3 <> m1 -> m3 <>m2 -> CongH_L L1 L2 
  -> m0 < length L1 -> m1 < length L1 -> m2 < length L1 
  -> m3 < length L1 -> Cof (nth m0 L1 dP) (nth m1 L1 dP) (nth m2 L1 dP) 
     (nth m3 L1 dP) -> Cof (nth m0 L2 dP) (nth m1 L2 dP) (nth m2 L2 dP) (nth m3 L2 dP).
Proof. 
  intros. destruct H7 as [?[]].
  set (nth m0 L1 dP) as A.
  set (nth m1 L1 dP) as B.
  set (nth m2 L1 dP) as C.
  set (nth m3 L1 dP) as D. 
  set (nth m0 L2 dP) as A'.
  set (nth m1 L2 dP) as B'.
  set (nth m2 L2 dP) as C'.
  set (nth m3 L2 dP) as D'. 
  assert(diff_th A B C). {
  repeat split; apply H; auto. }
  assert(diff_th A' B' C'). {
  repeat split; apply H0; auto; rewrite <- H7; auto. }
  pose proof H15 as H15'. pose proof H16 as H16'.
  red in H15'. red in H16'.
  pose proof H1 as H1'.
  pose proof H2 as H2'.
  pose proof H3 as H3'.
  apply H13 in H1,H2,H3; auto.
  destruct (classic (ColH A B C)).
  - assert (ColH A' B' C').
    { apply (Cong_colh A B C); auto. }
    destruct H18 as [l].
    pose proof (f_exists l D') as [f[]].
    exists f. repeat split; auto; apply H20; tauto.
  - assert(~ColH A' B' C'). { apply (Cong_uncolh A B C); auto. }
    pose proof H18 as H18'. apply Incid_4_1 in H18 as [f'[]].
    exists f'. repeat split; try tauto.
    destruct (classic (ColH A' B' D')).
    apply (ColH_F A' B'); auto; try tauto.
    destruct (classic (ColH A' C' D')).
    apply (ColH_F A' C'); auto; try tauto.
    destruct (classic (ColH B' C' D')).
    apply (ColH_F B' C'); auto; try tauto.
    assert (~ColH A B D).
    { apply (Cong_uncolh A' B' D'); auto;
    try apply CongH_symmetry; try apply H13; auto; try apply H0; auto;
    try rewrite <- H7; auto; 
    repeat split; auto; try apply H; auto. }
    assert ( ~ColH A C D) as H23'.
    { apply (Cong_uncolh A' C' D'); auto;
    try apply CongH_symmetry; try apply H13; auto; try apply H0; auto;
    try rewrite <- H7; auto; 
    repeat split; auto; try apply H; auto. }
    pose proof H12 as H12'. 
    apply exists_He in H12 as [P1[]]; auto.
    destruct H24 as []. pose proof H24 as H9'.
    apply Incid_1 in H24 as [l[]].
    assert(Heteromeral_L D P1 l). { apply H25; tauto. }
    destruct H27 as [?[]].
    destruct H29 as [P2[]].
    assert(ColH A B P2). { exists l; tauto. }
    set [A;B;C] as l1. set [A';B';C'] as l2.
    assert(forall n m, n <> m -> n < length l1 -> m < length l1 ->
    nth n l1 dP <> nth m l1 dP /\ nth n l2 dP <> nth m l2 dP ).
    { destruct H15 as [?[]]. destruct H16 as [?[]].
      intros. simpl in H37,H38. 
      apply lt_or in H37,H38. destruct H37,H38. 
      assert((m=0/\n=1) \/ (m=1/\n=0)) as []. 
      { lia. }
      destruct H39; subst m; subst n. simpl. auto.
      destruct H39; subst m; subst n. simpl. auto.
      subst m. assert (n=0\/n=1) as []. lia. subst n; simpl; auto.
      subst n; simpl; auto. subst n. 
      assert (m=0\/m=1) as []. lia.
      subst m; simpl; auto. subst m; simpl; auto.
      subst n; subst m ; tauto. } 
    assert(forall n m , n <> m -> n < length l2 -> m < length l2 ->
    nth n l2 dP <> nth m l2 dP ).
    { intros. apply H32; auto. }
    assert(forall n m , n <> m -> n < length l1 -> m < length l1 ->
    nth n l1 dP <> nth m l1 dP ) as H33'.
    { intros. apply H32; auto. }
    assert(CongH_L l1 l2).
    { split. auto. 
      assert (forall m4 m5, m4 <> m5 -> m4 < length l1 
      -> m5 < length l1 -> CongH (nth m4 l1 dP) (nth m5 l1 dP) 
         (nth m4 l2 dP) (nth m5 l2 dP)). { intros.
      apply lt_or in H35,H36. destruct H35,H36.
      assert((m4=0/\m5=1) \/ (m4=1/\m5=0)) as []. 
      { lia. }
      destruct H37; subst m4; subst m5; simpl; auto.
      destruct H37; subst m4; subst m5; simpl; apply CongH_1_1; auto.
      subst m5. assert (m4=0 \/ m4=1) as []. lia.
      subst m4; simpl; auto.
      subst m4; simpl; auto. subst m4.
      assert (m5=0 \/ m5=1) as []. lia.
      subst m5; simpl; apply CongH_1_1; auto.
      subst m5; simpl; apply CongH_1_1; auto.
      destruct H34. rewrite H36; auto. }
      split; auto. intros. pose proof H38.
      apply not_ColH in H38.
      apply Theorem18; try (apply H34; auto; IST). n_ColH_P.
      apply (Cong_uncolh (nth m4 l1 dP) (nth m6 l1 dP) (nth m5 l1 dP)); 
      try (apply H34; auto; IST).
      repeat split; apply H32; auto; IST. n_ColH_P. } 
     destruct H12' as [f].
     assert (forall A, In A l1 -> Incid_P_F A f) as H36'. {
     intros. destruct H36 as [?|[|[|]]]; try subst A0; try tauto. } 
     assert(exists f, forall A, In A l1 -> Incid_P_F A f).
     { exists f. apply H36'. } 
     assert(exists f, forall A, In A l2 -> Incid_P_F A f).
     { exists f'. intros. destruct H37 as [?|[|[|]]]; 
       try subst A0; tauto. }
    set (Build_graph_f l1 H36 H33') as x.
    set (Build_graph_f l2 H37 H33) as y.
    assert(CongH_gf x y). { auto. }
    assert(Incid_P_F P1 f /\ Incid_P_F P2 f) as [].
    { split. eapply (ColH_F A C); eauto; tauto.
      eapply (ColH_F A B); eauto; tauto. } 
    assert ((forall A B C, In A l1 -> In B l1 -> In C l1 -> Cof A B C P2) /\ 
    (exists A B, In A l1 /\ In B l1 /\ A<>B /\ ColH A B P2) /\
    (exists A B C, In A l1 /\ In B l1 /\ In C l1 /\ ~ ColH A B C)) as [?[]].
    { repeat split; intros.
      exists f. repeat split; auto.
      exists A, B. repeat split; auto. apply in_eq. apply in_cons,in_eq.
      exists A,B,C. repeat split; auto. apply in_eq. apply in_cons,in_eq.
      apply in_cons,in_cons,in_eq. }
    assert ((forall A B C, In A l1 -> In B l1 -> In C l1 -> Cof A B C P1) /\ 
    (exists A B, In A l1 /\ In B l1 /\ A<>B /\ ColH A B P1)) as [].
    { split; intros. exists f. repeat split; auto.
      exists A, C. repeat split; try tauto. apply in_eq. apply in_cons,in_cons,in_eq. }
    assert(A'=nth 0 l2 dP /\ B'=nth 1 l2 dP /\ C'=nth 2 l2 dP ). { auto. }
    assert(A=nth 0 l1 dP /\ B=nth 1 l1 dP /\ C=nth 2 l1 dP ). { auto. }
    destruct H46 as [H58A[H58B H58C]].
    destruct H47 as [H59A[H59B H59C]].
    destruct (classic (C=P1 \/ A=P1)).
    + destruct H46; subst P1.
      assert(B<>P2). { intro. subst P2.
      apply BetH_1_1 in H30.
      assert(ColH D' B' C').
      apply (Cong_colh D B C); auto; 
      try apply H13; auto.
      repeat split; apply H; auto. 
      apply H22. ColH_P. }
      assert(A<>P2). { intro. subst P2.
      apply BetH_1_1 in H30.
      assert(ColH D' A' C'). 
      apply (Cong_colh D A C); auto; try apply H13; auto.
      repeat split; apply H; auto.
      apply H21. ColH_P. }
      assert(C<>P2). { IST. }
      assert (forall Q, In Q l1 -> P2<>Q). 
      { intros. destruct H49 as [?|[|[|]]]; try subst Q; auto. }
      pose proof (L1_T28 x y P2 H38 H41 H49 H42 H43).
      destruct H50 as [P2'[]]. destruct H50 as [?[]].
      assert(forall m, m<length l2 -> nth m l2 dP <> P2').
      { intros. replace P2' with (nth (length l2) (l2++[P2']) dP).
        rewrite <- app_nth1 with (l':=[P2']); auto.
        apply H52; try rewrite last_length; auto. lia.
        rewrite nth_middle. auto. }
      destruct H53 as [?[]].
      assert(forall m, m<length l2 -> CongH (nth m l1 dP) P2 (nth m l2 dP) P2').
      { intros. replace P2' with (nth (length l2) (l2++[P2']) dP).
        replace P2 with (nth (length l1) (l1++[P2]) dP).
        rewrite <- app_nth1 with (l':=[P2]); auto.
        rewrite <- app_nth1 with (l:=l2)(l':=[P2']); auto.
        apply H55; try rewrite last_length; auto. lia. 
        rewrite nth_middle; auto. rewrite nth_middle. auto. }
        assert(CongH D P2 D' P2').
        { apply (CongH_col A B D P2 A' B'); try tauto; auto; 
          try (repeat split; auto; apply H0; try rewrite <- H7; auto);
          try apply H13; auto; 
          try (try rewrite H58A; try rewrite H58B; apply H54; simpl; auto);
          try (try rewrite H58A; try rewrite H58B; 
          try rewrite H59A; try rewrite H59B; apply H57; simpl; auto). }
        assert(C'<>P2').
        { rewrite H58C. apply H54; auto. } 
        destruct H50 as [f0].
        assert(f'=f0). { apply H19. repeat split; apply H50;
        apply in_cons'; auto. apply in_eq. apply in_cons,in_eq.
        apply in_cons,in_cons,in_eq. } subst f0. 
        destruct (classic (D'=P2')). rewrite H60. apply H50. apply in_eq'.          
        assert(CongH C P2 C' P2').
        { rewrite H58C; rewrite H59C; apply H57; simpl; auto. }
        apply (Cong_bet D P2 C D' P2' C') in H30; auto; try apply H13; auto;
        try apply CongH_1_1; auto. 
        apply BetH_1_1 in H30. apply (ColH_F P2' C'); try tauto; auto. 
        ColH_P. apply H50. apply in_eq'.  
        repeat split; auto. apply H0; auto; rewrite <- H7; auto. 
        assert(A<>P2). { apply BetH_diff23 in H30. auto. }
        apply BetH_1_1 in H30. apply (ColH_com A P2 B D) in H46; try ColH_P. 
        tauto.
    + apply not_or_and in H46 as [].
      destruct (classic (B=P2 \/ A=P2)).
      * destruct H48; subst P2.
        assert(B<>P1). { IST. }
        assert (forall Q, In Q l1 -> P1<>Q). 
        { intros. destruct H49 as [?|[|[|]]]; try subst Q; auto. }
        pose proof (L1_T28 x y P1 H38 H44 H49 H45 H43).
        destruct H50 as [P1'[]]. destruct H50 as [?[]].
        assert(forall m, m<length l2 -> nth m l2 dP <> P1').
        { intros. replace P1' with (nth (length l2) (l2++[P1']) dP).
          rewrite <- app_nth1 with (l':=[P1']); auto.
          apply H52; try rewrite last_length; auto. lia.
          rewrite nth_middle. auto. }
        destruct H53 as [?[]].
        assert(forall m, m<length l2 -> CongH (nth m l1 dP) P1 (nth m l2 dP) P1').
        { intros. replace P1' with (nth (length l2) (l2++[P1']) dP).
          replace P1 with (nth (length l1) (l1++[P1]) dP).
          rewrite <- app_nth1 with (l':=[P1]); auto.
          rewrite <- app_nth1 with (l:=l2)(l':=[P1']); auto.
          apply H55; try rewrite last_length; auto. lia.
          rewrite nth_middle. auto. rewrite nth_middle; auto. }
        assert(CongH D P1 D' P1').
        { apply (CongH_col A C D P1 A' C'); try tauto; auto;
          try (repeat split; auto; apply H0; try rewrite <- H7; auto);
          try apply H13; auto; 
          try (try rewrite H58A; try rewrite H58C; apply H54; simpl; auto);
          try (try rewrite H58A; try rewrite H58C; 
          try rewrite H59A; try rewrite H59C; apply H57; simpl; auto). }
        assert(B'<>P1').
        { rewrite H58B. apply H54. simpl. lia. } 
        destruct H50 as [f0].
        assert(f'=f0) as H60'. { apply H19. repeat split; apply H50;
        apply in_cons'; auto. apply in_eq. apply in_cons,in_eq.
        apply in_cons,in_cons,in_eq. }
        destruct (classic (D'=P1')). 
        rewrite H60,H60'. apply H50. apply in_eq'.     
        assert(CongH B P1 B' P1').
        { rewrite H58B; rewrite H59B; apply H57; simpl; auto. }
        apply (Cong_bet D B P1 D' B' P1') in H30; auto; try apply H13; auto;
        try apply CongH_1_1; auto. 
        apply BetH_1_1 in H30. apply (ColH_F P1' B'); try tauto; auto. 
        ColH_P. rewrite H60'. apply H50.
        apply in_eq'. repeat split; auto. apply H0; auto; rewrite <- H7; auto. 
        apply BetH_1_1 in H30. apply (ColH_com A P1 C D) in H47; try ColH_P. 
        tauto.
      * apply not_or_and in H48 as [].
        assert(B<>P1 /\ C<>P2) as []. { split; IST. }
        assert (forall Q, In Q l1 -> P1<>Q). 
        { intros. destruct H52 as [?|[|[|]]]; try subst Q; auto. }
        pose proof (L1_T28 x y P1 H38 H44 H52 H45 H43).
        destruct H53 as [P1'[]]. destruct H53 as [?[]].
        assert (forall n m, n <> m -> n < length (l1 ++ [P1]) ->
        m < length (l1 ++ [P1]) -> nth n (l1 ++ [P1]) dP <> nth m (l1 ++ [P1]) dP).
        { apply gr_noteq'; auto. }      
        assert (forall A, In A (l1++[P1]) -> Incid_P_F A f) as H58'. {
        intros. destruct H58 as [?|[|[|[|]]]]; try subst A0; try tauto. }     
        assert(exists f, forall A, In A (l1++[P1]) -> Incid_P_F A f).
        { exists f. apply H58'. } 
        set (Build_graph_f (l1++[P1]) H58 H57) as x1.
        set (Build_graph_f (l2++[P1']) H53 H55) as y1.
        assert(CongH_gf x1 y1). { auto. }
        assert ((forall A B C, In A (l1++[P1]) -> In B (l1++[P1]) 
        -> In C (l1++[P1]) -> Cof A B C P2) /\ 
        (exists A B, In A (l1++[P1]) /\ In B (l1++[P1]) /\ A<>B /\ ColH A B P2) /\
        (exists A B C, In A (l1++[P1]) /\ In B (l1++[P1]) /\ In C (l1++[P1]) /\ ~ ColH A B C)) as [?[]].
        { repeat split; intros.
          exists f. repeat split; auto.
          exists A, B. repeat split; auto. apply in_eq. apply in_cons,in_eq.
          exists A,B,C. repeat split; auto. apply in_eq. apply in_cons,in_eq.
          apply in_cons,in_cons,in_eq. }
       assert(P2<>P1). { apply BetH_diff23 in H30; auto. } 
       assert (forall Q, In Q (l1++[P1]) -> P2<>Q). 
       { intros. destruct H64 as [?|[|[|[|]]]]; try subst Q; auto. }
       pose proof (L1_T28 x1 y1 P2 H59 H60 H64 H61 H62).
       destruct H65 as [P2'[]]. destruct H65 as [?[]].
       assert(forall m, m<length (l2++[P1']) -> nth m (l2++[P1']) dP <> P2').
       { intros. replace P2' with (nth (length (l2++[P1'])) ((l2++[P1'])++[P2']) dP).
         rewrite <- app_nth1 with (l':=[P2']); auto.
         apply H67; try lia; try rewrite last_length; auto. 
         rewrite nth_middle. auto. }
      destruct H68 as [?[]].
      assert(forall m, m<length (l2++[P1']) -> CongH (nth m (l1++[P1]) dP) P2 
      (nth m (l2++[P1']) dP) P2').
      { intros. replace P2' with (nth (length (l2++[P1'])) ((l2++[P1'])++[P2']) dP).
        replace P2 with (nth (length (l1++[P1])) ((l1++[P1])++[P2]) dP).
        rewrite <- app_nth1 with (l':=[P2]); auto.
        rewrite <- app_nth1 with (l:=(l2++[P1']))(l':=[P2']); auto.
        apply H70; try lia; try rewrite last_length; auto. 
        rewrite nth_middle. auto. rewrite nth_middle; auto. }
      assert(A'=nth 0 ((l2++[P1'])++[P2']) dP 
      /\ B'=nth 1 ((l2++[P1'])++[P2']) dP 
      /\ C'=nth 2 ((l2++[P1'])++[P2']) dP ). { auto. }
      assert(A=nth 0 ((l1++[P1])++[P2]) dP /\ 
      B=nth 1 ((l1++[P1])++[P2]) dP /\ 
      C=nth 2 ((l1++[P1])++[P2]) dP ). { auto. }
      assert(P1=nth 3 ((l1++[P1])++[P2]) dP /\ 
      P1'=nth 3 ((l2++[P1'])++[P2']) dP) as []. { auto. }
      assert(P2=nth 4 ((l1++[P1])++[P2]) dP /\ 
      P2'=nth 4 ((l2++[P1'])++[P2']) dP) as []. { auto. }
      destruct H73 as [H73A[H73B H73C]].
      destruct H74 as [H74A[H74B H74C]].
      assert(CongH D P1 D' P1').
      { apply (CongH_col A C D P1 A' C'); try tauto; auto;
        try (repeat split; auto; apply H0; try rewrite <- H7; auto);
        try apply H13; auto; 
        try (try rewrite H73A; try rewrite H73C; rewrite H76; apply H67; simpl; auto);
        try (try rewrite H73A; try rewrite H73C; rewrite H76; rewrite H75;
        try rewrite H74A; try rewrite H74C; apply H70; simpl; auto); try lia. }
      assert(B'<>P1'). { rewrite H73B, H76. apply H67; simpl; lia. } 
      destruct H65 as [f0].
      assert(f'=f0). { apply H19. repeat split; apply H65;
      apply in_cons'; auto. apply in_eq. apply in_cons,in_eq.
      apply in_cons,in_cons,in_eq. } subst f0.
      assert(Incid_P_F P2' f' /\ Incid_P_F P1' f') as [].
      { split; apply H65. apply in_eq'.  
        rewrite H76. apply nth_In; simpl; auto. }
      destruct (classic(D'=P2')). rewrite H81. auto.
      destruct (classic(D'=P1')). rewrite H82. auto.     
      assert(CongH D P2 D' P2').   
      { apply (CongH_col A B D P2 A' B'); try tauto; auto;
        try (repeat split; auto; apply H0; try rewrite <- H7; auto);
        try apply H13; auto; 
        try (try rewrite H73A; try rewrite H73B; rewrite H78; apply H67; simpl; auto);
        try (try rewrite H73A; try rewrite H73B; rewrite H78; rewrite H77;
        try rewrite H74A; try rewrite H74B; apply H70; simpl; auto); try lia. } 
      assert(CongH P1 P2 P1' P2').
      { rewrite H76, H75,H77,H78. apply H70; simpl; try lia. }
      assert(P1'<>P2'). { rewrite H76,H78. apply H67; simpl; auto. }
      apply (Cong_bet D P2 P1 D' P2' P1') in H30; auto; try apply H13; auto;
      try apply CongH_1_1; auto. 
      apply BetH_1_1 in H30. apply (ColH_F P1' P2'); auto.
      ColH_P. 
Qed.
 *)

(* Lemma only_thPoint : forall A B C A' B' C' P', diff_th A B C
  -> diff_th A' B' C' -> B'<>P' -> A'<>P' 
  -> CongH A B A' B' -> CongH A C A' C' -> CongH B C B' C' 
  -> CongH A C A' P' -> CongH B C B' P'
  -> C' = P'.
Proof.
  intros. unfold diff_th in *. spliter. 
  assert(Ipsilateral_P B' C' A' /\ Ipsilateral_P B' P' A') as [].
  { split; apply (Cong_Ips B C A); auto; try apply CongH_1_1; auto. }
  assert(A<>C). { destruct H4 as [?[]]. auto. }
  apply (Only_CongH A C) in H1 as [Q[]]; auto.
  assert(Q=C'). { apply H14; split; auto. apply exc_Ipsilateral_P; auto. }
  rewrite <- H15. apply H14; split; auto. apply exc_Ipsilateral_P; auto.
Qed.
 *)
(* Lemma CongH_colh : forall A B C P A' B' C' P', P<>C -> B<>P 
  -> B'<>P' -> A<>C -> B<>C -> A'<>C' -> B'<>C' 
  -> Ipsilateral_P B P A -> Ipsilateral_P B' P' A' 
  -> ColH A B C 
  -> CongH C A C' A' -> CongH C B C' B'
  -> CongH A B A' B' -> CongH A P A' P' -> CongH B P B' P' 
  -> CongH C P C' P'.
Proof.
  intros A B C P A' B' C' P' Hneq. intros. 
  pose proof H5. red in H13. spliter. clear H16.
  assert(ColH A C P). {
  apply ColH_com with (B:=B); auto. ColH_P. }
  pose proof H15 as H15'.
  pose proof H16 as H14'. 
  apply Is_He_P in H16 as []; auto.
  -  pose proof (Common_Ipsilateral_P C B P A H16 H5).
     assert(Ipsilateral_P C' B' A'). {
     apply (Cong_Ips C B A); auto.
     red in H6. tauto. apply CongH_1_1; auto. }
     apply exc_Ipsilateral_P in H6.
      pose proof (Common_Ipsilateral_P C' P' B' A' H18 H6).
      apply CongH_1_1.
      apply (Theorem20_seg'' A P C A');
      try apply exc_Ipsilateral_P; auto.
      apply CongH_1_1; auto.
  - red in H16. apply exc_Ipsilateral_P in H5.
     pose proof (BetH_Ipsilateral_P'' C A P B H16 H5).
     assert(BetH C' A' B').
     { apply (Cong_bet C A B); auto. }
     pose proof (BetH_Ipsilateral_P'' C' A' B' P' H18 H6).
     apply (CongH_3_eq C A P C' A' P'); auto.
Qed. 


Lemma CongH_col : forall A B C P A' B' C' P', ~ ColH A B C -> diff_th A' B' C' 
  -> CongH A B A' B' 
  -> CongH A C A' C' -> CongH B C B' C' 
  -> ColH A B P -> A<>P -> B<>P -> A'<>P' -> B'<>P'
  -> CongH A P A' P' -> CongH B P B' P'
  -> CongH C P C' P'.
Proof.
  intros. 
  pose proof H as H'. assert(~ColH A' B' C'). 
  apply (Cong_uncolh A B C); auto. red in H0.
  apply not_ColH in H. 
  assert(ColH A' B' P'). {
  apply (Cong_colh A B P); auto; repeat split; auto; tauto. }
  apply (Theorem12 A C P A'); try tauto.
  apply (ColH_n_ColH A B C) in H4 as []; auto.
  n_ColH_P. intro. 
  apply (ColH_com A' P' C' B') in H7; try ColH_P.
  apply H11. ColH_P. apply Is_He_P in H4 as []; auto; try tauto.
  - pose proof H4. apply (Cong_Ips B P A B' P' A') in H13; auto; 
    try apply CongH_1_1; auto. 
    apply (CongH_4_CongaH3) with (C:=B)(C':=B'); auto; try n_ColH_P.
    apply Theorem18; try n_ColH_P; try apply CongH_1_1; auto. 
    repeat split; auto. destruct H0; auto.
  - red in H4. pose proof H4. apply (Cong_bet B A P B' A' P') in H4; auto; 
    try apply CongH_1_1; auto. 
    apply (Theorem14 B) with (A':=B'); auto; try n_ColH_P.
    apply Theorem18; auto; try n_ColH_P; try apply CongH_1_1; auto.
    repeat split; auto. destruct H0; auto.
Qed.

Lemma only_thPoint : forall A B C A' B' C' P', B<>C -> diff_th A' B' C'
  -> B'<>P' -> A'<>P' -> Ipsilateral_P B C A
  -> CongH A B A' B' -> CongH A C A' C' -> CongH B C B' C' 
  -> CongH A C A' P' -> CongH B C B' P'
  -> C' = P'.
Proof.
  intros. destruct H0 as [?[]]. 
  assert(Ipsilateral_P B' C' A' /\ Ipsilateral_P B' P' A') as [].
  { split; apply (Cong_Ips B C A); auto; try apply CongH_1_1; auto. }
  assert(A<>C). { red in H3. IST. }
  apply (Only_CongH A C) in H0 as [Q[]]; auto.
  assert(Q=C'). { apply H14; split; auto. apply exc_Ipsilateral_P; auto. }
  rewrite <- H15. apply H14; split; auto. apply exc_Ipsilateral_P; auto.
Qed. *)

(* Lemma CongH_L_eq : forall l1 l2 P P', CongH_L l1 l2
  -> (forall n m, n<>m -> n<length l2 -> m <length l2 -> (nth n l2 dP) <> (nth m l2 dP))
  -> (forall Q : Point, In Q l2 -> P' <> Q)
  -> (forall n, n<length l1 -> CongH (nth n l1 dP) P (nth n l2 dP) P')
  -> CongH_L (l1++[P])(l2++[P']).
Proof.
  intros. destruct H as [?[]].
  assert(length (l1 ++ [P]) = length (l2 ++ [P'])) as H'.
  { rewrite last_length,last_length,H. auto. }
  split; auto.
  assert(forall m1 m2, m1 <> m2 ->
  m1 < length (l1 ++ [P]) ->
  m2 < length (l1 ++ [P]) ->
  CongH (nth m1 (l1 ++ [P]) dP) (nth m2 (l1 ++ [P]) dP) 
  (nth m1 (l2 ++ [P']) dP)(nth m2 (l2 ++ [P']) dP)).
  { intros. apply gr_CongH; auto. }
  split; auto. intros. pose proof H9.
  apply not_ColH in H9.
  apply Theorem18; try apply H5; auto; try IST.
  n_ColH_P. apply (Cong_uncolh (nth m0 (l1 ++ [P]) dP)
  (nth m2 (l1 ++ [P]) dP) (nth m1 (l1 ++ [P]) dP)); 
  try apply H5; auto; try IST.
  assert(forall n m, n<>m -> n<length (l2++[P']) -> m <length (l2++[P'])
  -> (nth n (l2++[P']) dP) <> (nth m (l2++[P']) dP)).
  { apply gr_noteq'; auto. } 
  repeat split; apply H11; auto; try IST; rewrite <- H'; auto. n_ColH_P.
Qed.  *)



(* Lemma L1_T29_aux : forall x y P, CongH_g x y 
  -> (forall Q, In Q (@g_fun x) -> P<>Q)
  -> (exists A B, In A (@g_fun x) /\ In B (@g_fun x) /\ A<>B /\ Ipsilateral_P B P A)
  ->  exists! P', (forall n m, n<>m -> n<length ((@g_fun y)++[P']) 
     -> m < length ((@g_fun y)++[P'])
     -> nth n ((@g_fun y)++[P']) dP <> nth m ((@g_fun y)++[P']) dP) 
     /\ CongH_L ((@g_fun x)++[P]) ((@g_fun y)++[P']).
Proof.
  intros. 
  destruct H1 as [A[B[?[?[]]]]].
  pose proof H1 as H1'. pose proof H2 as H2'.
  apply In_nth with (d:=dP) in H1,H2.
  destruct H1 as [n0[]]. destruct H2 as [n1[]].
  set (nth n0 (@g_fun y) dP) as A'. 
  set (nth n1 (@g_fun y) dP) as B'.
  assert(P<>A /\ P<>B) as []. { split; apply H0; auto. }
  destruct H as [?[]].
  assert(A'<>B'). { apply g_noteq; try rewrite <- H; auto. IST. }
  assert(CongH A B A' B'). { rewrite <- H5, <- H6. apply H9; auto. IST. } 
  destruct (CongH_3_exists_Ips A B P A' B') as [P']; auto. spliter. 
  assert(forall Q', In Q' (@g_fun y) -> P'<>Q').
  { intros. intro. subst Q'.
    pose proof H17.
    apply In_nth with (d:=dP) in H18 as [m0[]].
    rewrite <- H in H18.
    set (nth m0 (@g_fun x) dP) as Q.
    assert(P'<>A').
    { red in H13. tauto. }
    assert(Q<>A /\ Q<>B) as [].
    { rewrite <- H5. rewrite <- H6.
      split; apply g_noteq; auto; IST. } 
    assert(P=Q). { apply (only_thPoint A' B' P' A B); auto; 
    try (apply CongH_symmetry; auto).
    repeat split; auto. 
    rewrite <- H5,<- H19. apply H9; auto. IST.
    rewrite <- H6,<- H19. apply H9; auto. IST. }
    assert(P<>Q). { apply H0; apply nth_In; auto. } tauto. } 
    assert(forall m, m < length (@g_fun x) ->
    CongH (nth m (@g_fun x) dP) P (nth m (@g_fun y) dP) P').
    { intros. destruct (classic (m=n0)).
      subst m. rewrite H5. auto.
      destruct (classic (m=n1)).
      subst m. rewrite H6. auto.
      set (nth m (@g_fun x) dP) as C. 
      set (nth m (@g_fun y) dP) as C'.
      assert(CongH C A C' A' /\ CongH C B C' B') as [].
      { split; try rewrite <- H6; try rewrite <- H5; apply H9; auto. }
      assert(P<>C). { apply H0. apply nth_In with (d:=dP); auto. }
      assert(A'<>P'). { red in H13. IST. }
      destruct (classic (ColH A B C)). 
      apply (CongH_colh A B C P A' B'); auto; 
      try apply g_noteq; try rewrite <- H; auto.
      rewrite <- H5. apply g_noteq; auto.
      rewrite <- H6. apply g_noteq; auto.
      apply (CongH_col A B C P A' B'); auto.
      repeat split; auto; apply g_noteq; auto; rewrite <- H; auto.
      rewrite <- H5. apply H9; auto. rewrite <- H6. apply H9; auto.
      destruct H4 as [?[?[]]]. ColH_P. }
    exists P'. split; intros.
    (* 存在性 *)
    - split. 
      + apply gr_noteq'; auto. apply g_noteq.
      + apply CongH_L_eq; auto. red; auto.
        apply g_noteq.
    - (* 唯一性 *)
      destruct H19,H20,H21.
      assert(forall m,
      m < length (@g_fun y) ->
      nth m (@g_fun y) dP <> x').
      { intros. replace x' with (nth (length (@g_fun y)) ((@g_fun y)++[x']) dP).
        rewrite <- app_nth1 with (l':=[x']); auto.
        apply H19; auto; try lia; rewrite last_length; auto.
        rewrite nth_middle. auto. }
      assert(forall m,
      m < length (@g_fun x) -> CongH (nth m (@g_fun x) dP) P (nth m (@g_fun y) dP) x').
      { replace P with (nth (length (@g_fun x)) ((@g_fun x)++[P]) dP).
        replace x' with (nth (length (@g_fun x)) ((@g_fun y)++[x']) dP).
        intros. rewrite <- app_nth1 with (l':=[P]); auto.
        rewrite <- app_nth1 with (l:=(@g_fun y)) (l':=[x']); 
        try rewrite <- H; auto.
        apply H21; try lia; rewrite last_length; auto.
        rewrite H, nth_middle; auto. rewrite nth_middle; auto. }
      apply (only_thPoint A B P A' B'); auto; try apply H23; try rewrite <- H; auto;
      try rewrite <- H6; try rewrite <-H5; try apply H24; auto.
      repeat split; auto. red in H13. IST.
Qed.
  

*)    

Lemma L1_T29_case1 : forall x y P, CongH_g x y 
  -> (forall Q, In Q (@g_fun x) -> P<>Q)
  -> (exists A B, In A (@g_fun x) /\ In B (@g_fun x) /\ A<>B /\ ColH A B P)
  -> exists! P', (forall n m, n<>m -> n<length ((@g_fun y)++[P']) 
     -> m < length ((@g_fun y)++[P'])
     -> nth n ((@g_fun y)++[P']) dP <> nth m ((@g_fun y)++[P']) dP) 
     /\ CongH_L ((@g_fun x)++[P]) ((@g_fun y)++[P']).
Proof.
  intros. apply lem_L1; auto; 
  apply g_noteq. 
 (*  destruct H1 as [A[B[?[?[]]]]].
  assert(P<>A /\ P<>B) as [].
  { split; apply H0; auto. }
  apply Is_He_P in H4 as []; auto.
  - eapply L1_T29_aux; auto.
    exists A,B. tauto.
  - apply BetH_Ipsilateral in H4. 
    eapply L1_T29_aux; auto.
    exists B,A.
    assert(B<>A). auto. 
    apply exc_Ipsilateral_P in H4. tauto. *)
Qed. 

Lemma L1_T29_case2: forall x y P P1 P2 A B C, CongH_g x y
  -> In A (@g_fun x) -> In B (@g_fun x) -> In C (@g_fun x) 
  -> In P1 (@g_fun x) -> ~ ColH A B C 
  -> ColH A B P2 -> ColH P P1 P2
  -> (forall Q, In Q (@g_fun x) -> P<>Q) 
  -> (forall Q, In Q (@g_fun x) -> P2<>Q) 
  -> (forall A B, In A (@g_fun x) -> In B (@g_fun x) -> A<>B -> ~ ColH A B P ) 
  -> exists! P' , (forall n m, n<>m -> n<length ((@g_fun y)++[P']) 
     -> m < length ((@g_fun y)++[P']) 
     -> nth n ((@g_fun y)++[P']) dP <> nth m ((@g_fun y)++[P']) dP) 
     /\ CongH_L ((@g_fun x)++[P]) ((@g_fun y)++[P']).
Proof.
  intros. assert(A<>B). 
  { apply not_ColH in H4. tauto. }
  destruct (L1_T29_case1 x y P2) as [P2'[]]; auto.
  exists A,B; tauto.
  destruct H11.
  assert(forall n m, n <> m ->
  n < length ((@g_fun x) ++ [P2]) ->
  m < length ((@g_fun x) ++ [P2]) -> 
  nth n ((@g_fun x) ++ [P2]) dP <> nth m ((@g_fun x) ++ [P2]) dP).
  { apply gr_noteq'; auto. apply g_noteq. }
  set (Build_graph ((@g_fun x)++[P2]) H14) as x'. 
  set (Build_graph ((@g_fun y)++[P2']) H11) as y'.
  assert(P2<>P1). { apply H8; auto. } 
  assert(P<>P2) as H17'. { intro. 
  apply H9 in H10; auto. subst P. tauto. }
  assert(forall Q, In Q ((@g_fun x) ++ [P2]) -> P <> Q).
  { apply noteq_in; auto. }
  destruct (L1_T29_case1 x' y' P) as [P'[]]; auto.
  exists P1,P2. repeat split; auto.  
  apply in_cons'; auto. apply in_eq'. ColH_P.
  destruct H17.
  exists P'. split.
  - split. intros.
    eapply (noteq_remove) with (P1:=P2'); eauto.
    eapply remove_Cong with (P1:=P2) (P1':=P2'); eauto.
  - intros P'' []. 
    assert(forall n m, n <> m ->
    n < length ((@g_fun x) ++ [P]) ->
    m < length ((@g_fun x) ++ [P]) -> 
    nth n ((@g_fun x) ++ [P]) dP <> nth m ((@g_fun x) ++ [P]) dP).
    { apply gr_noteq'; auto. apply g_noteq. }
    set (Build_graph ((@g_fun x)++[P]) H22) as x''. 
    set (Build_graph ((@g_fun y)++[P'']) H20) as y''.
    destruct (L1_T29_case1 x'' y'' P2) as [P2''[]]; auto.
    apply noteq_in; auto.
    exists P, P1. repeat split; auto.
    apply in_eq'. apply in_cons'; auto. 
    destruct H23.
    assert(P2'=P2''). { apply H12. 
    split. intros. apply (noteq_remove) with (P1:=P''); auto.
    apply (remove_Cong) with (P1:=P)(P1':=P''); auto. }
    subst P2''. apply H18.
    split. intros. apply noteq_exc; auto.
    apply exc_Cong; auto.
Qed.
      
        
Lemma L1_T29 : forall x y P, CongH_g x y 
  -> (forall Q, In Q (@g_fun x) -> P<>Q)
  -> (exists A B C, In A (@g_fun x) /\ In B (@g_fun x) /\ In C (@g_fun x)
       /\ ~ ColH A B C /\ Cof A B C P)
  -> exists! P', (forall n m, n<>m -> n<length ((@g_fun y)++[P']) 
     -> m < length ((@g_fun y)++[P'])
     -> nth n ((@g_fun y)++[P']) dP <> nth m ((@g_fun y)++[P']) dP) 
     /\ CongH_L ((@g_fun x)++[P]) ((@g_fun y)++[P']).
Proof.
  intros. destruct (classic (exists A B, In A (@g_fun x) 
  /\ In B (@g_fun x) /\ A<>B /\ ColH A B P)).
  apply L1_T29_case1; auto.
  destruct H1 as [A[B[C]]]. spliter.
  pose proof H5 as Huncolh.
  apply not_ColH in H5. spliter.
  assert(forall A0 B0, In A0 (@g_fun x) 
  -> In B0 (@g_fun x) -> A0 <> B0 -> ~ ColH A0 B0 P) as H2'.
  { intros. intro. apply H2. exists A0,B0. tauto. } 
  assert(~ColH A B P). { intro. apply H2.
  exists A,B; auto. }
  destruct (exists_He A B C P) as [P1[]]; auto.
  destruct H11 as []. 
  apply Incid_1 in H11 as [l[]]. clear H13.
  assert(Heteromeral_L P P1 l). { apply H12; tauto. }
  destruct H13 as [?[]].
  destruct H15 as [P2[]].
  assert(ColH A B P2). { exists l; tauto. }
  apply BetH_1_1 in H16.
  assert(P1<>P) as Hneq. 
  { intro. subst P1. elim (H2' A C); auto. }
  assert(P1<>P2 /\ P<>P2). { split; IST. }
  destruct (classic (In P1 (@g_fun x))).
  - apply (L1_T29_case2 x y P P1 P2 A B C); auto. ColH_P.
    intros. intro. subst Q. elim (H2'  P1 P2); try tauto. 
    ColH_P.
  - assert(forall Q, In Q (@g_fun x) -> P1 <> Q).
    { intros. intro. subst Q. tauto. }
    destruct (classic (In P2 (@g_fun x))).
    + apply L1_T29_case2 with P2 P1 A C B; auto. n_ColH_P. 
    + destruct (L1_T29_case1 x y P1) as [P1'[]]; auto.
      exists A,C. auto.
      destruct H22. 
      assert(forall n m, n <> m ->
      n < length ((@g_fun x) ++ [P1]) ->
      m < length ((@g_fun x) ++ [P1]) -> 
      nth n ((@g_fun x) ++ [P1]) dP <> nth m ((@g_fun x) ++ [P1]) dP).
      { apply gr_noteq'; auto. apply g_noteq. }
      set (Build_graph ((@g_fun x)++[P1]) H25) as x'. 
      set (Build_graph ((@g_fun y)++[P1']) H22) as y'.
      assert(forall Q, In Q ((@g_fun x) ++ [P1]) -> P2 <> Q).
      { apply noteq_in. IST. intros. IST. } 
      destruct (L1_T29_case1 x' y' P2) as [P2'[]]; auto. 
      exists A,B. repeat split; try apply in_cons'; auto.
      destruct H27. 
      assert(forall n m, n <> m ->
      n < length ((@g_fun x') ++ [P2]) ->
      m < length ((@g_fun x') ++ [P2]) -> 
      nth n ((@g_fun x') ++ [P2]) dP <> nth m ((@g_fun x') ++ [P2]) dP).
      { apply gr_noteq'; auto. }
      set (Build_graph ((@g_fun x')++[P2]) H30) as x''. 
      set (Build_graph ((@g_fun y')++[P2']) H27) as y''.
      assert(forall Q, In Q ((@g_fun x') ++ [P2]) -> P <> Q).
      { apply noteq_in; auto. tauto. apply noteq_in; auto. }
      destruct (L1_T29_case1 x'' y'' P) as [P'[]]; auto.
      exists P1,P2. repeat split; auto.
      apply in_cons'. apply in_eq'. apply in_eq'. tauto. ColH_P.
      destruct H32. exists P'. split.
      * split. intros.
        apply (noteq_remove) with (P1:=P1'); auto. intros.
        apply (noteq_remove) with (P1:=P2'); auto.
        apply remove_Cong with (P1:=P1) (P1':=P1'); auto.
        apply remove_Cong with (P1:=P2) (P1':=P2'); auto.
      * intros P'' []. 
        assert(forall Q, In Q ((@g_fun x)++[P]) -> P1 <> Q).
        { apply noteq_in; auto. } 
        assert(forall n m, n <> m ->
        n < length ((@g_fun x) ++ [P]) ->
        m < length ((@g_fun x) ++ [P]) -> 
        nth n ((@g_fun x) ++ [P]) dP <> nth m ((@g_fun x) ++ [P]) dP).
        { apply gr_noteq'; auto. apply g_noteq. }
        set (Build_graph ((@g_fun x)++[P]) H38) as x1. 
        set (Build_graph ((@g_fun y)++[P'']) H35) as y1.
        destruct (L1_T29_case1 x1 y1 P1) as [P1''[]]; auto.
        exists A,C. repeat split; auto; apply in_cons'; auto.
        destruct H39.
        assert(P1'=P1''). { apply H23. 
        split. intros. apply (noteq_remove) with (P1:=P''); auto.
        apply (remove_Cong) with (P1:=P)(P1':=P''); auto. }
        subst P1''.  
        assert(forall Q, In Q (((@g_fun x)++[P1])++[P]) -> P2 <> Q).
        { apply noteq_in; auto. IST. } 
        assert(forall n m, n <> m ->
        n < length (((@g_fun x)++[P1])++[P]) ->
        m < length (((@g_fun x)++[P1])++[P]) -> 
        nth n (((@g_fun x)++[P1])++[P]) dP <> nth m (((@g_fun x)++[P1])++[P]) dP).
        { apply gr_noteq'; auto. apply noteq_in; auto. }
        assert(forall n m, n <> m ->
        n < length (((@g_fun y)++[P1'])++[P'']) ->
        m < length (((@g_fun y)++[P1'])++[P'']) -> 
        nth n (((@g_fun y)++[P1'])++[P'']) dP <> 
        nth m (((@g_fun y)++[P1'])++[P'']) dP).
        { intros. apply noteq_exc; auto. } 
        set (Build_graph (((@g_fun x)++[P1])++[P]) H43) as x2. 
        set (Build_graph (((@g_fun y)++[P1'])++[P'']) H44) as y2.
        destruct (L1_T29_case1 x2 y2 P2) as [P2''[]]; auto.
        red. apply exc_Cong; auto.
        exists P,P1. repeat split; auto. apply in_eq'.
        apply in_cons'. apply in_eq'. ColH_P.
        destruct H45.
        assert(P2'=P2''). { apply H28. 
        split. intros. apply (noteq_remove) with (P1:=P''); auto.
        apply (remove_Cong) with (P1:=P)(P1':=P''); auto. }
        subst P2''. apply H33.
        split. intros. apply noteq_exc; auto.
        apply exc_Cong; auto.
Qed.
    

Corollary ColH_tP1 : forall A B, ColH A B A.
Proof.
  intros. pose proof (ColH_tP A B). ColH_P.
Qed.

Corollary ColH_tP2 : forall A B, ColH A B B.
Proof.
  intros. pose proof (ColH_tP B A); ColH_P.
Qed. 

Lemma gr_CongH_eq : forall L L' P P', length L = length L' ->
  (forall n m, n<>m -> n < length (L++[P]) -> m < length (L++[P]) ->
  CongH (nth n (L++[P]) dP) (nth m (L++[P]) dP)(nth n (L'++[P']) dP) (nth m (L'++[P']) dP))
  -> forall m, m < length L -> CongH (nth m L dP) P (nth m L' dP) P'.
Proof.
  intros. replace P with (nth (length L) (L++[P]) dP).
  2: apply nth_middle.
  replace P' with (nth (length L) (L'++[P']) dP).
  2: rewrite H; apply nth_middle.
  replace (nth m L dP) with (nth m (L++[P]) dP).
  replace (nth m L' dP) with (nth m (L'++[P']) dP).
  apply H0; try rewrite last_length; lia.
  rewrite app_nth1; auto. rewrite <- H. auto.
  rewrite app_nth1; auto.
Qed. 

Lemma Cof_ConHg : forall x y m0 m1 m2 m3, CongH_g x y
  -> m0 < length (@g_fun x) -> m1 < length (@g_fun x) 
  -> m2 < length (@g_fun x) -> m3 < length (@g_fun x)
  -> Cof (nth m0 (@g_fun x) dP) (nth m1 (@g_fun x) dP) 
         (nth m2 (@g_fun x) dP) (nth m3 (@g_fun x) dP) 
  -> Cof (nth m0 (@g_fun y) dP) (nth m1 (@g_fun y) dP) 
    (nth m2 (@g_fun y) dP) (nth m3 (@g_fun y) dP).
Proof.
  intros.  
  set (nth m0 (@g_fun x)  dP) as A.
  set (nth m1 (@g_fun x) dP) as B.
  set (nth m2 (@g_fun x) dP) as C.
  set (nth m3 (@g_fun x) dP) as D. 
  set (nth m0 (@g_fun y) dP) as A'.
  set (nth m1 (@g_fun y) dP) as B'.
  set (nth m2 (@g_fun y) dP) as C'.
  set (nth m3 (@g_fun y) dP) as D'. 
  destruct (classic (A'=B')).
  rewrite H5. apply Cof_2; auto.
  destruct (classic (A'=C')).
  rewrite H6. apply Cof_13; auto.
  destruct (classic (A'=D')).
  rewrite H7. apply Cof_14; auto.
  destruct (classic (B'=C')).
  rewrite H8. apply Cof_23; auto.
  destruct (classic (B'=D')).
  rewrite H9. apply Cof_24; auto.
  destruct (classic (C'=D')).
  rewrite H10. apply Cof_34; auto.
  pose proof H as H'. destruct H as [?[]].
  assert(m0<>m1 /\m0<>m2 /\m1<>m2 /\m0<>m3 /\m1<>m3 /\ m2<>m3).
  { repeat split; IST. } spliter.
  assert(A<>B /\ A<>C /\ B<>C /\ A<>D /\ B<>D /\ C<>D).
  { repeat split; apply g_noteq; auto. }
  spliter.
  assert(diff_th A B C). { red. tauto. } 
  assert(diff_th A' B' C'). { red. auto. }
  apply H11 in H13,H14,H15,H16,H17,H18; auto. 
  destruct (classic (ColH A B C)).
  - assert (ColH A' B' C').
    { apply (Cong_colh A B C); auto. }
    apply ColH_cof with (A:=D') in H28. Cof_P.
  - assert(~ColH A' B' C'). 
    { apply (Cong_uncolh A B C); auto. }
    pose proof H28 as H23'.
    apply Incid_4_1 in H28 as [f'[]].
    exists f'. repeat split; try tauto.
    destruct (classic (ColH A' B' D')).
    apply (ColH_F A' B'); auto; try tauto.
    destruct (classic (ColH A' C' D')).
    apply (ColH_F A' C'); auto; try tauto.
    destruct (classic (ColH B' C' D')).
    apply (ColH_F B' C'); auto; try tauto.
    assert (~ColH A B D).
    { apply (Cong_uncolh A' B' D'); try red; try tauto;
      apply CongH_symmetry; tauto. }
    assert ( ~ColH A C D) as H28'.
    { apply (Cong_uncolh A' C' D'); try red; try tauto;
      apply CongH_symmetry; tauto. }
    assert ( ~ColH B C D) as H28''.
    { apply (Cong_uncolh B' C' D'); try red; try tauto;
      apply CongH_symmetry; tauto. }
    pose proof H4 as H4'. 
    apply exists_He in H4 as [P1[]]; auto.
    destruct H34 as []. pose proof H34 as H9'.
    apply Incid_1 in H34 as [l[]].
    assert(Heteromeral_L D P1 l). { apply H35; tauto. }
    destruct H37 as [?[]].
    destruct H39 as [P2[]].
    assert(diff_th P1 P2 D). { repeat split; IST. }
    assert(ColH A B P2). { exists l; tauto. }
    destruct (classic (In P1 (@g_fun x))). 
    + apply In_nth with (d:=dP) in H43 as [x0[]].
      set (nth x0 (@g_fun y) dP) as  P1'.
      assert(ColH A' C' P1'). 
      { destruct (classic (A'=P1')).
      rewrite H45. apply ColH_tP1; auto.
      destruct (classic (C'=P1')). rewrite H46.
      apply ColH_tP2; auto.
      assert(m0<>x0 /\ m2<>x0) as []. { split; IST. }
      assert(diff_th A C P1). { repeat split; 
      try rewrite <- H44; auto; apply g_noteq; auto. }
      apply Cong_colh with A C P1; auto;
      try rewrite <- H44; apply H11; auto. }
      assert(Incid_P_F P1' f'). { apply ColH_F with A' C'; tauto. }
      assert(CongH P1 D P1' D') as Hd1.
      { rewrite <- H44. apply H11; auto. IST. } 
      destruct (classic (In P2 (@g_fun x))).
      * apply In_nth with (d:=dP) in H47 as [x1[]].
        assert(x0<>x1/\ x0<>m3 /\x1<>m3).
        { red in H41. repeat split; IST. }
        spliter.
        set (nth x1 (@g_fun y) dP) as  P2'.
        assert (P1'<>P2'). { apply g_noteq; try rewrite <- H; auto. }
        apply H11 in H51,H49,H50; auto.
        apply ColH_F with P1' P2'; auto. 
        apply BetH_1_1 in H40.
        apply Cong_colh with P1 P2 D; auto; try ColH_P;
        try rewrite <- H44; try rewrite <- H48; auto.
        apply ColH_F with A' B'; auto. 
        destruct (classic (A'=P2')). rewrite H56.
        apply ColH_tP1; auto.
        destruct (classic (B'=P2')). rewrite H57.
        apply ColH_tP2; auto.
        assert(m0<>x1 /\ m1<>x1) as []. split; IST.
        assert(diff_th A B P2). { repeat split; 
        try rewrite <- H48; auto; apply g_noteq; auto. }
        apply Cong_colh with A B P2; auto;
        try rewrite <- H48; apply H11; auto.
      * assert (forall Q, In Q (@g_fun x) -> P2<>Q).
        { intros. IST. } 
        destruct (L1_T29 x y P2) as [P2'[]]; auto.
        exists A,B,C. repeat split; try apply nth_In; auto.
        apply (ColH_cof C) in H42. Cof_P.
        destruct H49,H51,H52.
        apply ColH_F with P2' P1'; auto.
        apply gr_noteq'_eq with (@g_fun y); auto.
        apply nth_In; try rewrite <- H; auto.
        apply BetH_1_1 in H40. red in H41.
        apply Cong_colh with P2 P1 D; auto; try apply CongH_1_1. 
        repeat split; try tauto. IST. 
        rewrite <- H44. apply gr_CongH_eq; auto.
        apply gr_CongH_eq; auto. ColH_P. 
        apply ColH_F with A' B'; try tauto.
        apply Cong_colh with A B P2; auto; 
        try apply gr_CongH_eq; auto.
        assert( P2<>A /\P2<>B) as [].
        { split; apply H48; auto; apply nth_In; auto. }
        repeat split; auto.
    + destruct (classic (In P2 (@g_fun x))).
      * apply In_nth with (d:=dP) in H44 as [x0[]].
        set (nth x0 (@g_fun y) dP) as P2'.
        assert(ColH A' B' P2'). { destruct (classic (A'=P2')).
        rewrite H46. apply ColH_tP1; auto.
        destruct (classic (B'=P2')). rewrite H47.
        apply ColH_tP2; auto.
        assert(m0<>x0 /\ m1<>x0) as []. { split; IST. }
        assert(diff_th A B P2). { repeat split; 
        try rewrite <- H45; auto; apply g_noteq; auto. }
        apply Cong_colh with A B P2; auto;
        try rewrite <- H45; apply H11; auto. }
        assert(Incid_P_F P2' f'). { apply ColH_F with A' B'; tauto. }
        assert (forall Q, In Q (@g_fun x) -> P1<>Q).
        { intros. IST. } 
        destruct (L1_T29 x y P1) as [P1'[]]; auto.
        exists A,B,C. repeat split; try apply nth_In; auto.
        apply (ColH_cof B) in H4. Cof_P.
        assert(CongH P2 D P2' D') as Hd2.
        { rewrite <- H45. apply H11; auto. IST. }
        destruct H49,H51,H52.
        apply ColH_F with P1' P2'; auto.
        apply gr_noteq'_eq with (@g_fun y); auto.
        apply nth_In; try rewrite <- H; auto.
        apply BetH_1_1 in H40. red in H41.
        apply Cong_colh with P1 P2 D; auto; try apply CongH_1_1. 
        rewrite <- H45. apply gr_CongH_eq; auto.
        apply gr_CongH_eq; auto. ColH_P. 
        apply ColH_F with A' C'; try tauto.
        apply Cong_colh with A C P1; auto; 
        try apply gr_CongH_eq; auto.
        assert( P1<>A /\P1<>C) as [].
        { split; apply H48; auto; apply nth_In; auto. }
        repeat split; auto.
      * assert(forall Q, In Q (@g_fun x) -> P1 <> Q).
        { intros. IST. }
        destruct (L1_T29_case1 x y P1) as [P1'[]]; auto.
        exists A,C. repeat split; auto; apply nth_In; auto.
        destruct H46. 
        assert(P1<>A /\ P1<>C) as [].
        { split; apply H45; apply nth_In; auto. }
        assert(ColH A' C' P1'). { destruct H48 as [?[]].
        apply Cong_colh with A C P1; auto;
        try apply gr_CongH_eq; auto.  
        repeat split; auto. } 
        assert(Incid_P_F P1' f'). { apply ColH_F with A' C'; tauto. }
        assert(forall Q, In Q (@g_fun x) -> P2 <> Q). 
        { intros. IST. }
        assert(forall n m, n <> m ->
        n < length ((@g_fun x) ++ [P1]) ->
        m < length ((@g_fun x) ++ [P1]) -> 
        nth n ((@g_fun x) ++ [P1]) dP <> nth m ((@g_fun x) ++ [P1]) dP).
        { apply gr_noteq'; auto. apply g_noteq. }
        set (Build_graph ((@g_fun x)++[P1]) H54) as x'. 
        set (Build_graph ((@g_fun y)++[P1']) H46) as y'.
        assert(forall Q, In Q ((@g_fun x) ++ [P1]) -> P2 <> Q).
        { apply noteq_in; auto. red in H41. IST. }
        destruct (L1_T29_case1 x' y' P2) as [P2'[]]; auto.
        exists A,B. repeat split; try apply in_cons'; auto; apply nth_In; auto.
        destruct H56. 
        assert(CongH P2 P1 P2' P1'). { apply CongH_1_1.
        replace P1' with (nth (length (@g_fun x)) ((@g_fun y)++[P1']) dP).
        replace P1 with (nth (length (@g_fun x)) ((@g_fun x) ++ [P1]) dP).
        destruct H58 as [?[]]. apply gr_CongH_eq; auto.
        red in H48; tauto. rewrite last_length; auto.
        apply nth_middle. rewrite H. apply nth_middle. } 
        apply remove_Cong in H58. destruct H58 as [?[]].
        destruct H48 as [?[]].
        apply ColH_F with P2' P1'; auto. 
        apply gr_noteq'_eq with (@g_fun y'); auto.
        apply in_eq'.
        apply BetH_1_1 in H40. red in H41.
        apply Cong_colh with P2 P1 D; auto;
        try (apply CongH_1_1; apply gr_CongH_eq; auto).
        repeat split; try tauto. IST.
        ColH_P.
        apply ColH_F with A' B'; try tauto.
        apply Cong_colh with A B P2; auto;
        try apply gr_CongH_eq; auto.
        assert( P2<>A /\P2<>B) as [].
        { split; apply H53; auto; apply nth_In; auto. }
        repeat split; auto.
Qed. 


Lemma Is_or_He_f : forall f D P, ~ Incid_P_F D f
  -> ~ Incid_P_F P f
  -> Heteromeral_f D P f \/ Ipsilateral_f D P f.
Proof.
  intros.
  destruct (classic (exists Q, BetH D Q P /\ Incid_P_F Q f)).
  - left. red. tauto.
  - right. red. tauto.
Qed.

(* Lemma Is_or_He_f : forall f A B C D P, ~ Cof A B C D 
  -> ~ Cof A B C P 
  -> Incid_P_F A f -> Incid_P_F B f -> Incid_P_F C f
  -> Heteromeral_f D P f \/ Ipsilateral_f D P f.
Proof.
  intros. assert(~Incid_P_F D f).
  { intro. apply H; exists f; auto. }
  assert(~Incid_P_F P f).
  { intro. apply H0; exists f; auto. }
  destruct (classic (exists Q, BetH D Q P /\ Incid_P_F Q f)).
  - left. red. tauto.
  - right. red. tauto.
Qed. *)

Lemma He_f_exc: forall A B f, Heteromeral_f A B f -> Heteromeral_f B A f.
Proof.
  intros. destruct H as [?[]].
  destruct H1 as [P[]].
  apply BetH_1_3 in H1.
  repeat split; auto. exists P; auto.
Qed.

(* Lemma ColH_Cof : forall A B C D, ColH B C D -> Cof A B C D.
Proof.
  intros. destruct H as [l].
  destruct (classic (Incid A l)).
  - pose proof (l_existsf l) as [f].
    exists f. repeat split; apply H1; tauto.
  - apply Theorem2_1 in H0 as [f[]].
    destruct H0. exists f. repeat split; auto; apply H2; tauto.
Qed. *)


Lemma uncof_exists : forall f A B D P, ~ Incid_P_F D f
  -> ~ Incid_P_F P f -> Incid_P_F A f -> Incid_P_F B f
  -> ~ Cof A B D P -> exists Q, Cof A B D Q /\ Heteromeral_f Q P f.
Proof.
  intros. destruct (Is_or_He_f f P D); auto.
  - exists D. split.
    apply Cof_34. apply He_f_exc; auto.
  - assert(D<>A). { IST. }
    pose proof H5. apply BetH_2 in H6 as [Q].
    exists Q. split. apply BetH_1_1 in H6.
    apply (ColH_cof B) in H6. Cof_P.
    apply He_f_exc.
    apply Theorem10_3 with (P:=D); auto.
    repeat split; auto.
    intro. apply H. assert(A<>Q). 
    apply BetH_diff23 in H6. auto.
    apply BetH_1_1 in H6. 
    apply (ColH_F A Q); auto. ColH_P.
    exists A. split; auto. 
    apply BetH_1_3; auto. 
Qed.  

(* Lemma uncof_exists : forall f A B C D P, Incid_P_F A f -> Incid_P_F B f
  -> Incid_P_F C f -> ~ Cof A B C D -> ~Cof A B C P
  -> ~Cof A B D P -> exists Q, Cof A B D Q /\ Heteromeral_f Q P f.
Proof.
  intros. assert (Heteromeral_f P D f \/ Ipsilateral_f P D f) as [].
  { apply (Is_or_He_f f A B C); auto. }
  - exists D. split; auto. 
    pose proof (Cof_2 D A B). Cof_P.
    apply He_f_exc; auto.
  - assert(D<>A). { apply not_Cof_2 in H4. auto. }
    pose proof H6 as H6'. apply BetH_2 in H6 as [Q].
    exists Q. split. apply BetH_1_1 in H6.
    apply (Cof_ColH B A) in H6; auto. Cof_P.
    pose proof (Cof_2 A B D). Cof_P.
    assert(~ Incid_P_F D f). { intro.
    apply H2. exists f. tauto. }
    assert(~ Incid_P_F Q f). {
    intro. pose proof H6. apply BetH_1_1 in H6. 
    apply H7. apply (ColH_F A Q); auto.
    apply BetH_diff23 in H9. auto. ColH_P. }
    assert(Heteromeral_f Q D f).
    { red. repeat split; auto.
      exists A. split; auto. 
      apply BetH_1_3; auto. }
    apply He_f_exc.
    apply Theorem10_3 with (P:=D); auto.
Qed.  
 *)

Corollary n_Cof_ColH : forall A B C D, ~ Cof A B C D -> ~ ColH A C D.
Proof.
  intros. intro.
  destruct H0 as [l].
  pose proof (l_existsf l) as [f].
  destruct (classic (Incid B l)).
  - apply H. exists f. 
    repeat split; apply H1; tauto.
  - apply Theorem2_1 in H2 as [f1[]].
    apply H. exists f1. destruct H2.
    repeat split; try tauto; apply H4; tauto.
Qed.

Lemma uncof_uncolh : forall A B C D, ~Cof A B C D 
  -> ~ColH A B D /\ ~ColH A C D /\ ~ColH B C D /\ ~ColH A B C.
Proof.
  intros. repeat split.
  apply n_Cof_ColH with C; n_Cof_P.
  apply n_Cof_ColH with B; n_Cof_P.
  apply n_Cof_ColH with A; n_Cof_P.
  apply n_Cof_ColH with D; n_Cof_P.
Qed.


Lemma L2_T29_aux: forall x y A B C D P1 P2 P, CongH_g x y 
  -> (forall Q, In Q (@g_fun x) -> P<>Q)
  -> (forall Q, In Q (@g_fun x) -> P2<>Q)
  -> P<>P2 -> P<>P1 -> P1<>P2 -> ColH P1 P2 P -> ~ColH A B C 
  -> ~ ColH P1 A P
  -> Cof A B D P1 -> Cof A B C P2 -> ~ Cof A B C D -> ~Cof A B D P
  -> In A (@g_fun x) -> In B (@g_fun x) -> In C (@g_fun x) 
  -> In D (@g_fun x) -> In P1 (@g_fun x) 
  -> exists! P', (forall n m, n<>m -> n<length ((@g_fun y)++[P']) 
     -> m < length ((@g_fun y)++[P'])
     -> nth n ((@g_fun y)++[P']) dP <> nth m ((@g_fun y)++[P']) dP) 
     /\ CongH_L ((@g_fun x)++[P]) ((@g_fun y)++[P']).
Proof.
  intros. 
  destruct (L1_T29 x y P2) as [P2'[]]; auto.
  exists A,B,C. tauto.
  destruct H17.
  assert( forall n m, n <> m ->
  n < length ((@g_fun x) ++ [P2]) ->
  m < length ((@g_fun x) ++ [P2]) -> 
  nth n ((@g_fun x) ++ [P2]) dP <> nth m ((@g_fun x) ++ [P2]) dP).
  { apply gr_noteq'; auto. apply g_noteq. }
  set (Build_graph ((@g_fun x)++[P2]) H20) as x'. 
  set (Build_graph ((@g_fun y)++[P2']) H17) as y'.
  assert(forall Q, In Q ((@g_fun x)++[P2]) -> P <> Q).
  { apply noteq_in; auto. }
  destruct (L1_T29 x' y' P) as [P'[]]; auto.
  exists A,P1,P2. repeat split; try apply in_eq'; 
  try apply in_cons'; auto.
  intro. apply (ColH_com P1 P2 A P) in H4; try ColH_P.
  tauto. apply ColH_cof. ColH_P. 
  destruct H22. exists P'. split.
  - split. intros. apply (noteq_remove) with (P1:=P2'); auto.
    apply remove_Cong with (P1:=P2) (P1':=P2'); auto.
  - intros P'' []. 
    assert(forall Q, In Q ((@g_fun x)++[P]) -> P2 <> Q).
    { apply noteq_in; auto. } 
    assert(forall n m, n <> m ->
    n < length ((@g_fun x) ++ [P]) ->
    m < length ((@g_fun x) ++ [P]) -> 
    nth n ((@g_fun x) ++ [P]) dP <> nth m ((@g_fun x) ++ [P]) dP).
    { apply gr_noteq'; auto. apply g_noteq. }
    set (Build_graph ((@g_fun x)++[P]) H28) as x''. 
    set (Build_graph ((@g_fun y)++[P'']) H25) as y''.
    destruct (L1_T29 x'' y'' P2) as [P2''[]]; auto.
    exists A,B,C. repeat split; try apply in_cons'; auto.
    destruct H29.
    assert(P2'=P2''). { apply H18. 
    split. intros. apply (noteq_remove) with (P1:=P''); auto.
    apply (remove_Cong) with (P1:=P)(P1':=P''); auto. }
    subst P2''. apply H23.
    split. intros. apply noteq_exc; auto.
    apply exc_Cong; auto.
Qed.

Lemma uncof_unIncid : forall A B C D f, ~ Cof A B C D
  -> Incid_P_F A f -> Incid_P_F B f -> Incid_P_F C f
  -> ~ Incid_P_F D f.
Proof.
  intros. intro. apply H. exists f; auto.
Qed.

Corollary Cof_ColH : forall A B C D D',
  C<>D -> Cof A B C D -> ColH C D D'
  -> Cof A B C D'.
Proof.
  intros. destruct H0 as [f].
  exists f. repeat(split; try(tauto)).
  eapply ColH_F; eauto; tauto.
Qed.

Lemma uncof_colh_uncof : forall A B C D A', ~Cof A B C D
  -> A'<>B -> ColH A B A' -> ~Cof A' B C D.
Proof.
  intros. 
  intro. assert(Cof C D B A'). Cof_P.
  apply Cof_ColH with (D':=A) in H3; auto.
  apply H. Cof_P. ColH_P. 
Qed.

    
Lemma L2_T29 : forall x y P, CongH_g x y -> (forall Q, In Q (@g_fun x) -> P<>Q)
  -> ~(exists A B C, In A (@g_fun x) /\ In B (@g_fun x) /\ In C (@g_fun x)
      /\ ~ ColH A B C /\ Cof A B C P)
  -> (exists A B C D, In A (@g_fun x) /\ In B (@g_fun x)/\ In C (@g_fun x) 
      /\ In D (@g_fun x) /\ ~ Cof A B C D)
  -> exists! P', (forall n m, n<>m -> n<length ((@g_fun y)++[P']) 
     -> m < length ((@g_fun y)++[P'])
     -> nth n ((@g_fun y)++[P']) dP <> nth m ((@g_fun y)++[P']) dP) 
     /\ CongH_L ((@g_fun x)++[P]) ((@g_fun y)++[P']).
Proof.
  intros. destruct H2 as [A[B[C[D]]]]. spliter.
  assert(~ColH A B C /\ ~ColH A B D) as [].
  { apply uncof_uncolh in H6. tauto. } 
  assert(~Cof A B C P /\ ~Cof A B D P) as [].
  { split; intro; apply H1. exists A,B,C. tauto.
    exists A,B,D. tauto. }
  pose proof H7 as H10'. apply Incid_4_1 in H7 as [f[]].
  clear H11. spliter.
  assert(exists Q, Cof A B D Q /\ Heteromeral_f Q P f).
  { eapply uncof_exists; eauto; 
    apply uncof_unIncid with A B C; auto.  }
  destruct H13 as [P1[]].
  destruct H14 as [?[]].
  destruct H16 as [P2[]].
  pose proof H16 as H16'.
  apply BetH_1_1 in H16'.
  pose proof H16 as H15'.
  apply BetH_diff_P in H15' as [?[]].
  assert(~ColH P1 A P). { 
  intro.  
  assert(A<>P1). IST.
  apply (Cof_ColH B D A P1 P) in H22.
  apply H10. Cof_P. Cof_P. ColH_P. }
  assert(Cof A B C P2). { exists f; auto. }
  assert(~ColH P2 A P). { assert(A<>P2). IST.
  intro. apply (Cof_ColH B C A P2 P) in H23.
  apply H9. Cof_P. Cof_P. ColH_P. }
  destruct (classic (In P1 (@g_fun x))).
  - assert(forall Q, In Q (@g_fun x) -> P2<>Q).
    { intros. intro. subst Q.
      apply H1. exists A,P1,P2. 
      repeat split; auto.
      assert(~ColH P1 P2 A). apply ColH_n_ColH with P; auto.
      n_ColH_P. ColH_P. n_ColH_P. 
      apply ColH_cof; auto. }
    apply (L2_T29_aux x y A B C D P1 P2 P); auto.
  - assert(forall Q, In Q (@g_fun x) -> P1<>Q).
    { intros. intro. subst Q. tauto. }
    destruct (classic (In P2 (@g_fun x))).
    + apply (L2_T29_aux x y A B D C P2 P1 P); auto.
      ColH_P. n_Cof_P. 
    + assert(forall Q, In Q (@g_fun x) -> P2<>Q).
      { intros. intro. subst Q. tauto. }
      destruct (L1_T29 x y P2) as [P2'[]]; auto.
      exists A,B,C. tauto. 
      destruct H28.
      assert( forall n m, n <> m ->
      n < length ((@g_fun x) ++ [P2]) ->
      m < length ((@g_fun x) ++ [P2]) -> 
      nth n ((@g_fun x) ++ [P2]) dP <> nth m ((@g_fun x) ++ [P2]) dP).
      { apply gr_noteq'; auto. apply g_noteq. }
      set (Build_graph ((@g_fun x)++[P2]) H31) as x'. 
      set (Build_graph ((@g_fun y)++[P2']) H28) as y'.
      assert(forall Q, In Q ((@g_fun x)++[P2]) -> P1 <> Q).
      { apply noteq_in; auto. }
      destruct (L1_T29 x' y' P1) as [P1'[]]; auto.
      exists A,B,D. repeat split; try apply in_cons'; auto.
      destruct H33.
      assert( forall n m, n <> m ->
      n < length ((@g_fun x') ++ [P1]) ->
      m < length ((@g_fun x') ++ [P1]) -> 
      nth n ((@g_fun x') ++ [P1]) dP <> nth m ((@g_fun x') ++ [P1]) dP).
      { apply gr_noteq'; auto. }
      set (Build_graph ((@g_fun x')++[P1]) H36) as x''. 
      set (Build_graph ((@g_fun y')++[P1']) H33) as y''.
      assert(forall Q, In Q ((@g_fun x')++[P1]) -> P <> Q).
      { apply noteq_in; auto. apply noteq_in; auto. }
      destruct (L1_T29 x'' y'' P) as [P'[]]; auto.
      exists A,P1,P2. repeat split; try apply in_eq'; 
      try apply in_cons'; auto. apply in_cons'; auto.
      apply in_eq'. intro. apply (ColH_com P1 P2 A P) in H16'; try ColH_P.
      tauto. IST. apply ColH_cof. ColH_P. 
      destruct H38. exists P'. split.
      * split. intros. apply (noteq_remove) with (P1:=P2'); auto.
        intros. apply (noteq_remove) with (P1:=P1'); auto.
        apply remove_Cong with (P1:=P2) (P1':=P2').
        apply remove_Cong with (P1:=P1) (P1':=P1');  auto.
      * intros P'' []. 
        assert(forall Q, In Q ((@g_fun x)++[P]) -> P2 <> Q).
        { apply noteq_in; auto. } 
        assert(forall n m, n <> m ->
        n < length ((@g_fun x) ++ [P]) ->
        m < length ((@g_fun x) ++ [P]) -> 
        nth n ((@g_fun x) ++ [P]) dP <> nth m ((@g_fun x) ++ [P]) dP).
        { apply gr_noteq'; auto. apply g_noteq. }
        set (Build_graph ((@g_fun x)++[P]) H44) as x1. 
        set (Build_graph ((@g_fun y)++[P'']) H41) as y1.
        destruct (L1_T29 x1 y1 P2) as [P2''[]]; auto.
        exists A,B,C. repeat split; try apply in_cons'; auto.
        destruct H45.
        assert(P2'=P2''). { apply H29. 
        split. intros. apply (noteq_remove) with (P1:=P''); auto.
        apply (remove_Cong) with (P1:=P)(P1':=P''); auto. }
        subst P2''. 
        assert(forall Q, In Q (((@g_fun x)++[P2])++[P]) -> P1 <> Q).
        { apply noteq_in; auto.  } 
        assert(forall n m, n <> m ->
        n < length (((@g_fun x)++[P2])++[P])->
        m < length (((@g_fun x)++[P2])++[P]) -> 
        nth n (((@g_fun x)++[P2])++[P]) dP <> nth m (((@g_fun x)++[P2])++[P]) dP).
        { apply gr_noteq'; auto. apply noteq_in; auto. }
        assert(forall n m, n <> m ->
        n < length (((@g_fun y)++[P2'])++[P''])->
        m < length (((@g_fun y)++[P2'])++[P'']) -> 
        nth n (((@g_fun y)++[P2'])++[P'']) dP <> 
        nth m (((@g_fun y)++[P2'])++[P'']) dP).
        { intros. apply noteq_exc; auto. }     
        set (Build_graph (((@g_fun x)++[P2])++[P]) H49) as x2. 
        set (Build_graph (((@g_fun y)++[P2'])++[P'']) H50) as y2. 
        destruct (L1_T29 x2 y2 P1) as [P1''[]]; auto.
        apply exc_Cong. auto. 
        exists A,B,D. repeat split; 
        try apply in_cons'; try apply in_cons'; auto.
        destruct H51.
        assert(P1'=P1''). { apply H34. 
        split. intros. apply (noteq_remove) with (P1:=P''); auto.
        apply (remove_Cong) with (P1:=P)(P1':=P''); auto. }
        subst P1''. apply H39.
        split. intros. apply noteq_exc; auto.
        apply exc_Cong; auto.
Qed.


Lemma BetH_uncolh : forall A B C A' C', ~ ColH A B C
  -> BetH A B A' -> BetH C B C' -> ~ ColH B A' C'.
Proof. 
  intros. intro. assert(B<>A' /\ B<>C') as []. 
  { split; eapply BetH_diff23; eauto. }
  apply BetH_1_1 in H0,H1.
  destruct H0,H1,H2.
  apply (line_eq B A' x x1) in H3; try tauto.
  subst. apply (line_eq B C' x0 x1) in H4; try tauto. 
  subst. apply H. exists x1; tauto.
Qed.

Lemma BetH_unColH' : forall A B C D,
  ~ColH A B C -> BetH A D B ->
  ~ColH A D C /\ ~ColH B D C.
Proof.
  intros. pose proof H0.
  apply BetH_Ipsilateral in H0.
  apply (unColH_Ipsilateral_P' C) in H0; try n_ColH_P.
  apply BetH_1_3 in H1.
  apply BetH_Ipsilateral in H1.
  apply (unColH_Ipsilateral_P' C) in H1; try n_ColH_P.
  split; n_ColH_P. 
Qed.

Lemma BetH_COLH : forall A B C C', BetH C B C'
  -> ColH C' B A -> ColH C B A.
Proof. 
  intros. pose proof H. 
  apply BetH_1_1 in H1. 
  apply ColH_com with (C:=C) in H0. 
  apply ColH_com with C'; try ColH_P.
  apply BetH_1_2 in H; auto.
  apply BetH_diff23 in H; auto.
  ColH_P.
Qed.

Lemma ColH_Incid : forall A B C l, B<>C -> ColH A B C -> Incid B l 
  -> Incid C l -> Incid A l.
Proof.
  intros. destruct H0.
  apply (line_eq B C l x) in H; try tauto.
  subst; tauto.
Qed. 

Lemma BetH_col : forall A B C l, BetH A B C -> Incid B l 
  -> Incid C l -> Incid A l.
Proof.
  intros. apply ColH_Incid with B C; auto.
  apply BetH_diff23 with A; auto.
  apply BetH_1_1; auto.
Qed. 

Lemma MidPoint_cong_case1: forall A B A' B' M, BetH A M A'
  -> BetH B M B' -> BetH A M B -> BetH A' M B'.
Proof.
  intros. 
  assert(Ipsilateral_P A B' M).
  apply Heteromeral_Heteromeral_P with B; auto; apply BetH_1_3; auto.
  apply BetH_Ipsilateral_P'' with A; auto.
  apply BetH_1_3; auto.
Qed.

Lemma MidPoint_cong_case2: forall A B A' B' M, BetH A M A'
  -> BetH B M B' -> Ipsilateral_P A B M -> Ipsilateral_P A' B' M.
Proof.
  intros. assert(BetH B M A').
  apply Ipsilateral_Heteromeral_P with A.
  apply exc_Ipsilateral_P; auto. 
  apply BetH_1_3; auto.
  apply Heteromeral_Heteromeral_P with B; apply BetH_1_3; auto.
Qed.

Lemma BetH_uncol : forall A B A' B' M, BetH A M A'
  -> BetH B M B' -> ~ ColH A M B -> ~ ColH A' M B'.
Proof.
  intros. intro. apply BetH_COLH with (C:=A) in H2; auto.
  apply BetH_COLH with (A:=A) in H0; auto. 
  apply H1. ColH_P. ColH_P.
Qed.

Lemma MidPoint_cong: forall A B A' B' M, MidPoint M A A'
  -> MidPoint M B B' -> A<>B -> CongH A B A' B'.
Proof.
  intros. unfold MidPoint in *. spliter.
  destruct (classic (ColH A B M)).
  - destruct H4 as [l].
    assert(Incid A' l /\ Incid B' l) as [].
    apply BetH_1_3 in H,H0.
    split; eapply BetH_col; eauto; tauto. 
    assert(ColH M A B). exists l; tauto.
    apply Is_He_P in H7. 2:apply BetH_diff12 in H; auto.
    2:apply BetH_diff12 in H0; auto.
    destruct H7.
    apply Theorem20_seg'' with M M; auto; try apply CongH_1_1; auto.
    apply  MidPoint_cong_case2 with A B; auto.
    apply CongH_3 with M M; auto.
    apply MidPoint_cong_case1 with A B; auto.
    apply CongH_1_1; auto.
  - assert(~ColH A' M B').
    apply BetH_uncol with A B; auto; n_ColH_P.
    apply Theorem12 with M M; try apply CongH_1_1; auto. n_ColH_P. n_ColH_P.
    apply (Cor1_Theorem14 A M B A' B') in H0; auto; try n_ColH_P.
    apply CongaH_symmetry; auto. n_ColH_P.
    apply CongH_4_exc in H0. tauto.
Qed.


Lemma CongH_1_cor : forall A B A' P, A <> B -> P <> A' -> 
  exists! B', BetH B' A' P /\ CongH A B A' B'.
Proof.
  intros. apply BetH_2 in H0 as [Q].
  assert(A'<>Q). { apply BetH_diff23 with P; auto. }
  destruct (CongH_only A B A' Q) as [B'[]]; auto. 
  destruct H2.
  exists B'. split. split; auto.
  apply BetH_Ipsilateral_P' with Q.
  apply BetH_1_3; auto.
  apply exc_Ipsilateral_P; auto.
  intros. apply H3. split; try tauto.
  apply Heteromeral_Heteromeral_P with P.
  tauto. apply BetH_1_3; auto.
Qed.
  

Lemma MidPoint_only : forall A M B B', MidPoint M A B
  -> MidPoint M A B' -> B=B'.
Proof.
  intros. destruct H,H0.
  assert (A<>M).  apply BetH_diff12 with B; auto. 
  destruct (CongH_1_cor A M M A) as [B''[]]; auto.
  assert(B''=B'). apply H5. split.
  apply BetH_1_3; auto. apply CongH_1_1 in H2. tauto.
  subst. symmetry. apply H5. split.
  apply BetH_1_3; auto. apply CongH_1_1 in H1. tauto.
Qed.

Lemma exc_MidPoint : forall A B C, MidPoint A B C
  -> MidPoint A C B.
Proof. 
  intros. destruct H. split.
  apply BetH_1_3; auto.
  apply BetH_diff_P in H. spliter.
  apply CongH_symmetry; auto.
Qed.

     
Lemma BetH_diff : forall A B A' B' M, MidPoint M A A'
  -> MidPoint M B B' -> A<>B -> A'<>B'.
Proof.
  intros. intro. subst.
  apply H1. apply MidPoint_only with B' M;
  apply exc_MidPoint; auto.
Qed.
  
   
Lemma Mid_uncolh : forall A B C A' B' C' M, ~ ColH A B C
  -> MidPoint M A A'
  -> MidPoint M B B'
  -> MidPoint M C C'
  -> ~ ColH A' B' C'.
Proof.
  intros. pose proof H.
  apply not_ColH in H. spliter.
  apply Cong_uncolh with A B C; auto; 
  try apply MidPoint_cong with M; auto.
  repeat split; eapply BetH_diff; eauto.
Qed.
  

Lemma Midpoint_Conga : forall A A' B B' C C' M, ~ ColH A B C 
  -> MidPoint M A A' -> MidPoint M B B' 
  -> MidPoint M C C' -> CongaH A B C A' B' C'.
Proof.
  intros. pose proof H.
  apply not_ColH in H3. spliter.
  assert(~ColH A' B' C').
  eapply Mid_uncolh; eauto.
  apply Theorem18; auto; try n_ColH_P; 
  apply MidPoint_cong with M; auto.
Qed.


Fact exc_Right : forall A B C, Right_angle A B C ->
  Right_angle C B A.
Proof.
  intros. destruct H.
  split. n_ColH_P. intros. 
  assert(C<>B). { apply not_ColH in H. IST. }
  pose proof (BetH_2 C B H2) as [P].
  pose proof H3. apply H0 in H4.
  assert(A<>C' /\ B<>C') as []. { 
  apply BetH_diff_P in H1. tauto. }
  assert(~ ColH C B C'). {
  apply (ColH_n_ColH A B C C') in H as []; auto.
  n_ColH_P. apply BetH_1_1; auto. }
  pose proof H7 as H7'.
  apply (Cor1_Theorem14 C B C' P A) in H7; auto. 
  assert(C<>P /\ B<>P) as [].
  { apply BetH_diff_P in H3. tauto. } 
  apply BetH_1_1 in H3.
  assert(~ColH A B P). { 
  apply (ColH_n_ColH C B A) in H3 as []; auto; n_ColH_P. }
  apply CongaH_symmetry in H7; auto. 
  assert(CongaH A B C C B C'). { eapply Theorem19; eauto. }
  apply CongH_4_exc in H11. tauto. apply BetH_1_3; auto.
Qed.

Corollary Right_B : forall A B C D, Right_angle A B D ->
  BetH A B C -> Right_angle C B D.
Proof. 
  intros. apply exc_Right in H.
  pose proof H as H'.
  destruct H. pose proof H0. 
  apply H1 in H0.
  apply (BetH_unColH A B D) in H2.
  apply Cor_Theorem21 in H0; auto. 
  apply exc_Right. auto.
  n_ColH_P. n_ColH_P.
Qed. 

Corollary Right_Isp : forall A B C D, 
  Right_angle A B C -> Ipsilateral_P C D B -> Right_angle A B D.
Proof.
  intros. pose proof H. destruct H1.
  assert(A<>B). { apply not_ColH in H1. tauto. }
  apply SamePoint_Ipsilateral_P in H3.
  pose proof (CongH_4_CongaH1 A B C A D H1 H3 H0).
  pose proof (unColH_Ipsilateral_P' A B C D H1 H0).
  pose proof (Cor_Theorem21 A B C A B D H5 H4 H). auto.
Qed.

Corollary Right_Isp1 : forall A B C A' C', 
  Right_angle A B C -> Ipsilateral_P A A' B
  -> Ipsilateral_P C C' B -> Right_angle A' B C'.
Proof.
  intros. pose proof (Right_Isp A B C C' H H1).
  apply exc_Right in H2. 
  pose proof (Right_Isp C' B A A' H2 H0).
  apply exc_Right in H3. auto.
Qed.

(* Definition Perp_at X A B C D := 
   A <> B /\ C <> D /\ ColH X A B /\ ColH X C D /\
  forall U V, ColH U A B -> ColH V C D -> X<>U
  -> X<>V -> Right_angle U X V.  *)


Corollary Right_exists : forall A B P, ~ ColH A B P
  -> exists C, Right_angle A B C /\ Ipsilateral_S A B C P.
Proof.
  intros. pose proof Cor2_Theorem14.
  destruct H0 as [A'[B'[C']]]. 
(*   pose proof H0.
  destruct H1. *)
  destruct (CongH_4_exists A' B' C' P A B) as [C[]]; auto.
  red in H0. tauto.
  exists C. split; auto.
  eapply Cor_Theorem21; eauto.
  apply Ipsilateral_S_notline in H1. tauto.
Qed.


Lemma MidPoint_construct : forall A B, A<>B -> exists C, MidPoint B A C.
Proof.
  intros. apply BetH_2 in H as [C'].
  pose proof H. apply BetH_diff_P in H.
  destruct (CongH_1 A B B C') as [C[]]; try tauto.
  exists C. split. apply BetH_Ipsilateral_P'' with C'; auto.
  apply exc_Ipsilateral_P; auto.
  apply CongH_1_1 in H2. tauto.
Qed.


Lemma BetH_un_colh : forall A B C P, BetH A B C
  -> ~ ColH P B A -> ~ ColH B C P.
Proof.
  intros. 
  apply ColH_n_ColH with A. 
  apply BetH_1_2 in H; auto.
  apply BetH_diff23 in H; auto. 
  n_ColH_P. apply BetH_1_1; auto.
Qed.  

Lemma BetH_un_colh' : forall A B C P, BetH A B C
  -> ~ ColH P A C -> ~ ColH C B P.
Proof.
  intros. 
  apply ColH_n_ColH with A. 
  apply BetH_diff12 in H; auto.
  apply BetH_diff23 in H; auto. 
  n_ColH_P. apply BetH_1_1 in H; ColH_P.
Qed. 
  

Lemma Right_ColH1 :forall A B C U, Right_angle A B C 
  -> ColH B A U -> B<>U
  -> Right_angle U B C.
Proof.
  intros. pose proof H.
  destruct H. apply not_ColH in H as [HA[]].
  apply Is_He_P in H0; auto.
  destruct H0.
  - eapply Right_Isp1; eauto.
    apply SamePoint_Ipsilateral_P. auto.
  - red in H0. eapply Right_B in H2; eauto. 
Qed.

Lemma Per_Mid : forall A B C P, ~ ColH P B A -> MidPoint B A C 
  -> CongH P A P C -> Right_angle P B A .
Proof.
  intros. destruct H0. 
  assert( ~ColH B C P). eapply BetH_un_colh; eauto.
  split; auto. 
  intros. apply CongH_4_CongaH2 with C; auto. n_ColH_P.
  apply Theorem18; auto; try n_ColH_P.
  apply CongH_self; apply not_ColH in H; tauto.
  apply Heteromeral_Heteromeral_P with A; apply BetH_1_3; auto.
Qed.

(* 中垂线 *)
Lemma Mid_Per : forall A B C P, MidPoint B A C 
  -> Right_angle P B A -> CongH P A P C.
Proof.
  intros. destruct H. destruct H0.
  apply Theorem12 with B B.
  n_ColH_P. apply BetH_un_colh with (P:=P) in H; auto. n_ColH_P. 
  apply CongH_self. apply not_ColH in H0. IST.
  apply CongH_1_1 in H1. tauto.
  apply H2. auto.
Qed.

Lemma MidPoint_Only : forall A B M1 M2, MidPoint M1 A B
  -> MidPoint M2 A B -> M1 = M2.
Proof.
  intros. destruct H,H0.
  destruct (classic (M1=M2)); auto.
  destruct (Theorem5 A M1 M2 B); auto;  
  apply BetH_diff_P in H,H0; spliter.
  - assert(grlinese A M2 A M1).
    repeat split; auto. 
    exists M2. split; auto. apply CongH_self; auto.
    assert(grlinese B M1 B M2).
    repeat split; auto.
    exists M1. split. apply CongH_self; auto.
    apply BetH_1_3; auto.
    apply (seg_trans_2 A M2) in H1; auto.
    apply (seg_trans_1 A M2) in H11; auto.
    apply gr_notCongH in H11. tauto.
  - assert(grlinese A M1 A M2).
    repeat split; auto. 
    exists M1. split; auto. apply CongH_self; auto.
    assert(grlinese B M2 B M1).
    repeat split; auto.
    exists M2. split. apply CongH_self; auto.
    apply BetH_1_3; auto.
    apply (seg_trans_2 A M1) in H2; auto.
    apply (seg_trans_1 A M1) in H11; auto.
    apply gr_notCongH in H11. tauto.
Qed.


Lemma Inangle_BetH_In : forall A O B A' B' P Q,
 BetH A O A' -> BetH B O B' -> BetH P O Q
  -> InAngle_Point A O B P -> InAngle_Point A' O B' Q.
Proof. 
  intros. destruct H2. 
  split.
  - apply BetH_Ipsilateral_S' with A; auto.
    apply exc_Ipsilateral_S'.
    assert(Heteromeral_S O A P Q).
    { apply BetH_Heteromeral_S; auto.
      apply Ipsilateral_S_notline in H2. tauto. }
    assert( Heteromeral_S O A B Q).
    { apply Ipsilateral_Heteromeral_S with P; auto.
      apply exc_Heteromeral_S; auto. }
    apply Heteromeral_S_ComPoint with B; auto.
    apply BetH_Heteromeral_S; auto.  
    apply Ipsilateral_S_notline in H2. tauto.
  - apply BetH_Ipsilateral_S' with B; auto.
    apply exc_Ipsilateral_S'.
    assert(Heteromeral_S O B P Q).
    { apply BetH_Heteromeral_S; auto.
      apply Ipsilateral_S_notline in H3. tauto. }
    assert( Heteromeral_S O B A Q).
    { apply Ipsilateral_Heteromeral_S with P; auto.
      apply exc_Heteromeral_S; auto. }
    apply Heteromeral_S_ComPoint with A; auto.
    apply BetH_Heteromeral_S; auto.  
    apply Ipsilateral_S_notline in H3. tauto.
Qed.


Lemma InAngle_uncolh : forall A B C P, InAngle_Point A B C P
  -> ~ ColH A B P /\ ~ ColH C B P.
Proof.
  intros. destruct H.
  split. apply Ipsilateral_S_notline in H as []. n_ColH_P.
  apply Ipsilateral_S_notline in H0 as []. n_ColH_P.
Qed.

Lemma Mid_Cong_BetH : forall A O B A' B' P Q,
   ~ColH A O B -> BetH A O A' -> BetH B O B' ->
   CongH O A O B -> CongH O A' O B' ->
   MidPoint P A B -> MidPoint Q A' B' ->
   BetH P O Q.
Proof.
  intros. destruct H4,H5. 
   assert(InAngle_Point A O B P).
  { split; apply Ipsilateral_P_S;
    try n_ColH_P; apply BetH_Ipsilateral; auto.
    apply BetH_1_3; auto. }
  pose proof H8 as H8'.
  apply InAngle_uncolh in H8 as []. 
  assert(P<>O).
  { apply not_ColH in H8.  IST. } 
  destruct (BetH_2 P O) as [P']; auto.
  assert(InAngle_Point A' O B' P'). 
  { apply Inangle_BetH_In with A B P; auto. }
  destruct (joint_Inangle_Ray' A' O B' P') as [Q'[]]; auto.
  assert(BetH P O Q'). 
  { apply BetH_1_3, BetH_Ipsilateral_P' with P'; auto.
  apply BetH_1_3; auto. } 
  assert(InAngle_Point A' O B' Q'). { 
  apply Ray_InAngle with P'; auto. } 
  pose proof H16 as H16'.
  apply InAngle_uncolh in H16 as []. 
  assert(CongH A' Q' B' Q').
  { apply Theorem12 with O O; try n_ColH_P; auto.
    apply CongH_self. red in H13. IST.
    apply Theorem19 with A O P; auto.
    assert(CongaH A' O Q' P O A).
    { apply Cor1_Theorem14; auto. n_ColH_P. } 
    apply CongH_4_exc in H18. tauto.
    apply Theorem19 with B O P; auto.
    assert(CongaH B' O Q' P O B).
    { apply Cor1_Theorem14; auto. n_ColH_P. } 
    apply CongH_4_exc in H18. tauto.
    apply Theorem18; try n_ColH_P; auto. 
    apply CongH_1_1; auto. apply CongH_self; auto. }
  assert(Q=Q'). { apply MidPoint_Only with A' B'; red; auto. }
  subst. auto.
Qed.



(* 过直线外一点做直线的垂线 *)


Corollary Right_exists' : forall l C, ~ Incid C l
  -> exists X X', Right_angle X' X C /\ Incid X l /\ Incid X' l.
Proof.
  intros. destruct (Incid_3_1 l) as [A[B[]]]. 
  spliter.  assert(A<>C). IST.
  destruct (CongH_1_cor A C A B) as [Y[]]; auto.
  clear H5. spliter. 
  assert(Incid Y l).
  { eapply BetH_col; eauto. }
  destruct (Theorem26 C Y) as [P[]].
 (*  C<>Y *) IST.
  assert(Y <> P). apply BetH_diff23 in H7; auto.
  assert (A <> Y). apply BetH_diff12 in H4; auto.
  destruct (CongH_1_cor Y P Y A) as [Z[]]; auto.
  clear H12. spliter.
  destruct (CongH_1_cor Y A Y P) as [Q[]]; auto.
  clear H14. spliter.
  assert(Incid Z l).
  { eapply BetH_col; eauto. }
  assert(~Incid P l).
  { intro. apply H. apply BetH_col with P Y; auto. } 
  assert(~Incid Q l).
  { intro. apply H16. apply BetH_col with Y Q; auto. 
    apply BetH_1_3; auto. } 
  destruct (MidPoint_construct Q Z) as [Q'].
 (*  Q <> Z *) IST. destruct H18.
  assert(~Incid Q' l).
  { intro. apply H17. apply BetH_col with Z Q'; auto. } 
  destruct (CongH_1_cor Y C Y Q') as [C'[]]; auto; try IST.
  clear H22. spliter.
  assert(~Incid C' l).
  { intro. apply H20. apply BetH_col with Y C'; auto.
    apply BetH_1_3; auto. } 
  assert(~ColH Q Y Q') as H'. 
  { intro. assert(Q<>Q'). { apply BetH_1_2 in H18. auto. } 
    apply BetH_1_1 in H18 as [].
    destruct H24. assert(x=x0). 
    apply line_eq with Q Q'; try tauto. subst x.
    assert(x0=l). { apply line_eq with Z Y; try tauto.
    apply BetH_diff12 with A; auto. }
    subst x0. tauto. }
     (*  BetH C Y Q *)
  assert(BetH C Y Q). 
  { apply lem1_1_T5 with P; auto.
   apply BetH_1_3; auto. }
  assert(C<>C'). { intro. subst C'. 
  assert(Ipsilateral_P Q Q' Y). 
  apply Heteromeral_Heteromeral_P with C;
  try (apply BetH_1_3; auto).
  apply H'. red in H25. spliter. ColH_P. }
  destruct (Theorem26 C C') as [X[]]; auto.
  assert(BetH Z Y X).
  { apply Mid_Cong_BetH with Q Q' C C'; 
    unfold MidPoint; try apply BetH_1_3; auto.
   (* CongH Y Q Y Q' *)
   assert(~ColH Y A P /\ ~ColH Y Z Q) as [].
   { split; apply unColH_t with l; auto. 
     apply BetH_diff12 in H11; auto. } 
   apply Mid_Per with Z. red; auto.
   apply Cor_Theorem21 with Y P A; auto.
   apply Theorem12; auto. n_ColH_P.
   apply Cor1_Theorem14; auto. n_ColH_P.
   apply exc_Right,Per_Mid with C. 
   n_ColH_P. apply exc_MidPoint. red; auto.
   apply CongH_symmetry; auto. } 
  assert(Incid X l). { apply ColH_Incid with Z Y; auto.
  apply BetH_diff12 with A; auto.
  apply BetH_1_1 in H28. ColH_P. }
  exists X,Y. split; auto.
  (* Right_angle Y X C *)
  apply Per_Mid with C'; auto.
  apply unColH_t with l; auto. 
  apply BetH_diff23 with Z; auto.
  red; auto.  
Qed.


Lemma unColH_BetH_Ips : forall A B C D M,
  Ipsilateral_S A B C D -> BetH A M B
  -> ~ColH B M C /\ ~ColH A M D /\ ~ColH A M C /\ ~ColH B M D.
Proof.
  intros. apply Ipsilateral_S_notline in H as [].
  pose proof (BetH_unColH' A B C M H H0). 
  pose proof (BetH_unColH' A B D M H1 H0). 
  tauto.
Qed. 


Lemma Right_ColH : forall A B C U V, Right_angle A B C 
  -> ColH B A U -> ColH B C V -> B<>U -> B<>V
  -> Right_angle U B V.
Proof.
  intros.
  pose proof (Right_ColH1 A B C U H H0 H2).
  apply exc_Right in H4.
  pose proof (Right_ColH1 C B U V H4 H1 H3).
  apply exc_Right. auto.
Qed.

(* Lemma outAngle_gr : forall A B C D, OutAngle_Point A B C D 
  -> Ipsilateral_S A B C D -> grangle A B D A B C.
Proof.
  intros. pose proof H0. 
  apply Ipsilateral_S_notline in H1 as [].
  repeat split; auto. exists D. 
  split. apply exc_Ipsilateral_S'; auto.
  split. auto. apply CongH_4_self. auto.
Qed. *)

Lemma ColH_Right_aux : forall A B C D, Ipsilateral_S A B C D -> Right_angle A B C
  -> Right_angle A B D -> ColH C B D.
Proof.
  intros. 
  pose proof H0. pose proof H1.
  destruct (classic (ColH C B D)); auto.
  destruct H2,H3.
  assert(CongaH A B C A B D). 
  eapply Theorem21; eauto.
  pose proof H2.
  apply exc_Ipsilateral_S' in H.
  apply thAngle_In_Out in H as []; auto; destruct H.
  - apply InAngle_gr,gr_notCongaH in H. tauto.
  - apply InAngle_gr,gr_notCongaH in H. 
    apply CongaH_symmetry in H7; tauto.
Qed.

Lemma He_BetH_Ips : forall A B C D C', Heteromeral_S A B C D
  -> BetH C B C' -> Ipsilateral_S A B C' D.
Proof.
  intros. apply Heteromeral_S_ComPoint with C; auto.
  apply exc_Heteromeral_S', BetH_Heteromeral_S; auto.
  apply Heteromeral_S_notline in H as []. n_ColH_P.
Qed.     
   
Lemma ColH_Right : forall A B C D, Cof A B C D -> Right_angle A B C
  -> Right_angle A B D -> ColH C B D.
Proof.
  intros. 
  pose proof H0. pose proof H1.
  destruct H2,H3.
  apply Is_or_He in H as []; auto.
  - eapply ColH_Right_aux; eauto.
  - assert(C<>B). { apply not_ColH in H2. IST. }
    apply BetH_2 in H6 as [C'].
    assert(ColH C' B D). {
    apply ColH_Right_aux with A; auto.
    eapply He_BetH_Ips; eauto.
    apply exc_Right,Right_B with C; auto.
    apply exc_Right. auto. }
    eapply BetH_COLH; eauto.
Qed.

Lemma Right_diff : forall A B C, Right_angle A B C
  -> A<>B/\ A<>C /\ B<>C.
Proof.
  intros. apply not_ColH. red in H. tauto.
Qed.


Lemma Col_cong : forall A B C P Q, ColH A B C -> ~ ColH A B P
  -> ~ ColH A B Q -> CongH A P A Q -> CongH B P B Q -> CongH C P C Q.
Proof.
  intros. destruct (classic (A=C)).
  subst A. auto. 
  destruct (classic (B=C)).
  subst B. auto.
  apply Theorem12 with A A; auto;
  try (apply ColH_n_ColH with B; auto; try n_ColH_P; try ColH_P).
  apply CongH_self; auto.
  assert(A<>B). apply not_ColH in H0; tauto.
  apply Is_He_P in H as []; auto.
  apply CongH_4_CongaH4 with B B; auto; try n_ColH_P.
  apply Theorem18; auto; try n_ColH_P.
  apply CongH_self; auto. apply CongH_1_1; auto.
  red in H.
  apply CongH_4_exc, Theorem14 with B B; auto; try n_ColH_P.
  apply Theorem18; auto; try n_ColH_P.
  apply CongH_self; auto. apply CongH_1_1; auto.
Qed.
  
(* Lemma uncof_uncolh : forall A B C D, ~Cof A B C D
  -> ~ColH A B D /\ ~ColH A C D /\ ~ColH B C D /\ ~ColH A B C.
Proof.
  intros. repeat split.
  apply n_Cof_ColH with C; n_Cof_P.
  apply n_Cof_ColH with B; n_Cof_P.
  apply n_Cof_ColH with A; n_Cof_P.
  apply n_Cof_ColH with D; n_Cof_P.
Qed. *)

Lemma cof_uncof_uncolh : forall A B C D P, C<>A -> Cof B C D A -> ~ Cof P B C D
  -> ~ ColH A C P.
Proof.
  intros. intro. 
  apply (Cof_ColH B D) with (D':=P) in H.
  apply H1. Cof_P. Cof_P. ColH_P. 
Qed.

Lemma uncof_cof_uncolh : forall A B C f, Incid_P_F A f 
  -> ~ Incid_P_F B f
  -> ColH A B C -> A<>C -> ~Incid_P_F C f.
Proof.
  intros. intro. apply H0. 
  apply ColH_F with A C; auto. ColH_P.
Qed.

Lemma Cof_uncof : forall A B P f, Incid_P_F A f 
  -> Incid_P_F B f -> ~ Incid_P_F P f -> A<>B
  -> ~ ColH A B P.
Proof.
  intros. intro. apply H1. 
  apply ColH_F with A B; auto.
Qed.

(* Lemma uncof_cof_uncolh' : forall A B C f, Incid_P_F A f 
  -> Incid_P_F B f -> ~ Incid_P_F C f
  -> A<>B  -> ~ ColH A B C.
Proof.
  intros. intro. apply H1. 
  apply ColH_F with A B; auto. 
Qed.
 *)

Corollary flat_eq : forall A B C f1 f2, ~ColH A B C 
  -> Incid_P_F A f1 -> Incid_P_F B f1 -> Incid_P_F C f1
  -> Incid_P_F A f2 -> Incid_P_F B f2 -> Incid_P_F C f2
  -> f1=f2.
Proof.
  intros. apply Incid_4_1 in H as [f[]].
  assert (f=f1). { apply H6. auto. }
  assert (f=f2). { apply H6. auto. }
  subst. auto.
Qed.


Lemma Cof_Incid : forall A B C D f, ~ ColH A B C
  -> Cof A B C D -> Incid_P_F A f -> Incid_P_F B f 
  -> Incid_P_F C f -> Incid_P_F D f.
Proof.
  intros.
  destruct H0 as [f0].
  assert(f0=f). apply flat_eq with A B C; try tauto.
  subst. tauto.
Qed.

Lemma uncolh_uncof_uncolh : forall A B C A' B' C', A'<>B'
  -> Cof A B C A' -> Cof A B C B' -> ~ Cof A B C C'
  -> ~ ColH A B C -> ~ ColH A' B' C'.
Proof.
  intros. pose proof H3 as H3'. 
  apply Incid_4_1 in H3 as [f[]]. 
  apply Cof_uncof with f; auto;
  try apply Cof_Incid with A B C; try tauto.
  apply uncof_unIncid  with A B C; tauto.
Qed.


Lemma Cof_com : forall A B C C' C'', Cof A B C C' -> Cof A B C C''
  -> ~ ColH A B C -> Cof A B C' C''.
Proof.
  intros. apply Incid_4_1 in H1 as [f[]].
  destruct H,H0.
  assert(f=x). apply H2; tauto.
  assert(f=x0). apply H2; tauto.
  subst f. subst x.
  exists x0. tauto.
Qed.


Lemma uncof_colh_uncolh: forall A B C P D0 D1, ~ Cof A B C P
  -> D0<>D1
  -> ColH A B D0 -> ColH B C D1 -> ~ ColH D0 D1 P.
Proof.
  intros. assert(~ColH A B C).
  apply uncof_uncolh with P; auto.
  pose proof H3.
  apply Incid_4_1 in H3 as [f[]].
  assert(Incid_P_F D0 f /\ Incid_P_F D1 f).
  { apply not_ColH in H4. 
    split. apply ColH_F with A B; tauto.
    apply ColH_F with B C; tauto. }
  intro. apply ColH_F with (f:=f) in H7; try tauto.
  apply H. exists f; tauto.
Qed.

 
Lemma uncol_cong : forall A B C D P Q, ~Cof A B C P
  -> ~Cof A B C Q -> Cof A B C D 
  -> CongH A P A Q -> CongH B P B Q -> CongH C P C Q
  -> CongH D P D Q.
Proof.
  intros. pose proof H as H'. 
  pose proof H0 as H0'. 
  apply uncof_uncolh in H,H0. spliter.
  destruct (classic(ColH A B D)).
  - apply Col_cong with A B; auto.
  - destruct (classic(ColH A C D)).
    + apply Col_cong with A C; auto.
    + destruct (classic(ColH B C D)).
      * apply Col_cong with B C; auto.
      * destruct (exists_He B C A D) as [D0[]]; auto.
        Cof_P. n_ColH_P. destruct H15.
        apply Incid_1 in H15 as [l[]]. clear H17.
        assert(Heteromeral_L D D0 l). { apply H16; tauto. }
        destruct H17 as [?[]].
        destruct H19 as [D1[]].
        assert(D0<>D1). IST.
        assert(ColH B C D1). exists l; tauto.
        apply Col_cong with D0 D1;
        try (apply uncof_colh_uncolh with A B C; auto; ColH_P). 
        apply BetH_1_1 in H20. ColH_P.
        apply Col_cong with B A; auto; n_ColH_P. 
        apply Col_cong with B C; auto.
Qed. 


(* 一直线垂直于一平面两条相交直线，则这条直线垂直于此平面 *)

Lemma Perp_flat : forall A B C D E, Right_angle A B C 
  -> Right_angle A B D -> ~ColH B C D -> B<>E -> Cof B C D E
  -> Right_angle A B E.
Proof.
  intros. assert(A<>B). apply Right_diff in H; tauto. 
  apply MidPoint_construct in H4 as [A'[]].
  assert (~Cof A B C D).
  { intro. apply ColH_Right in H6; auto. apply H1. ColH_P. }
  apply exc_Right. apply Per_Mid with A'. 
  apply cof_uncof_uncolh with C D; auto. Cof_P. n_Cof_P.
  red. auto.
  apply uncol_cong with B C D; auto. n_Cof_P.
  apply uncof_colh_uncof with (A':=A') in H6. n_Cof_P.
  apply BetH_diff23 in H4; auto.
  apply BetH_1_1; auto.
  apply CongH_1_1; auto.
  apply Mid_Per with B. red. auto.
  apply exc_Right. auto.
  apply Mid_Per with B. red. auto.
  apply exc_Right. auto.
Qed.


Lemma Per_mid_diff : forall A M A' B, Right_angle B A A'
  -> MidPoint M A A' -> B<>M.
Proof.
  intros. destruct H,H0.
  apply BetH_un_colh' with (P:=B) in H0; auto.
  apply not_ColH in H0. IST.
Qed.

Lemma Cof_colh_cof : forall A B A' B' M B'', B<>M 
  -> ~ ColH A A' B -> Cof A A' B B' -> ColH A M A' -> ColH B M B''
  -> Cof A A' B' B''.
Proof.
  intros. destruct H1 as [f].
  exists f. repeat split; try tauto.
  apply ColH_F with B M; try tauto.
  apply ColH_F with A A'; try tauto.
  2: ColH_P. apply not_ColH in H0 as []. auto.
Qed. 

Lemma Right_uncolh : forall A B C A' B' C', Cof A A' B B' 
  -> Cof A A' C C' -> A'<>B' -> ~ ColH A' A C'
  -> Right_angle B A A' 
  -> Right_angle C A A' 
  -> ~ColH B A C -> ~ ColH B' A' C'.
Proof.
  intros. intro. apply H5.
  apply ColH_Right with A'; try apply exc_Right; auto.
  assert(Cof B A A' C').
  apply Cof_ColH with B'; auto. 
  Cof_P. ColH_P. apply Cof_com with C'; auto; Cof_P.
Qed.
    

Lemma Conga_flat : forall A B C A' B' C', ~ ColH B A C
  -> Ipsilateral_S A A' B B' -> Ipsilateral_S A A' C C'
  -> Right_angle B A A' -> Right_angle A A' B'
  -> Right_angle C A A' -> Right_angle A A' C'
  -> CongaH B A C B' A' C'.
Proof.
  intros. assert(A<>A'). destruct H0. auto.
  destruct (Theorem26 A A') as [M]; auto.
  assert(B<>M). { eapply Per_mid_diff; eauto. }
  assert(C<>M). { eapply Per_mid_diff; eauto. }
  apply MidPoint_construct in H8 as [B''].
  apply MidPoint_construct in H9 as [C''].
  assert(~ColH B'' A' C'') as H'.
  { apply Mid_uncolh with B A C M; auto. } 
  apply Theorem19 with B'' A' C''; auto. 
  apply Right_uncolh with A B C; try apply Ips_Cof; auto.
  apply Right_diff in H3; IST.
  destruct H5. n_ColH_P.
  apply Midpoint_Conga with M; auto. 
  destruct H7,H8,H9.
  pose proof H7. apply BetH_1_1 in H7.
  assert(A<>M /\ M<>A') as [HAM HA'M].
  apply BetH_diff_P in H13. tauto.
  assert(~ColH A M B /\ ~ColH A M C) as [HAB HAC].
  { destruct H2,H4. split; apply ColH_n_ColH with A'; 
    auto; try ColH_P; n_ColH_P. }  
  assert(~ ColH A' M B'' /\ ~ ColH A' M C'') as [HA'B'' HA'C''].
  { split; eapply BetH_uncol; eauto. }
  assert(ColH B' A' B'').
  { apply ColH_Right with A; auto.
    apply Cof_colh_cof with B M; auto.
    apply BetH_diff12 with B''; auto.
    apply Ipsilateral_S_notline in H0. tauto. 
    apply Ips_Cof; auto. apply BetH_1_1; auto.
    apply Right_ColH1 with M; auto. 2: ColH_P.
    apply Cor_Theorem21 with M A B. n_ColH_P.
    apply Theorem18; try apply CongH_1_1; auto; 
    try n_ColH_P.
    apply MidPoint_cong with M. red; auto. red; auto.
    apply not_ColH in H as []. auto.  
    apply Right_ColH1 with A'; auto.
    apply exc_Right; auto. ColH_P. }
  assert(ColH C' A' C'').
  { apply ColH_Right with A; auto.
    apply Cof_colh_cof with C M; auto.
    apply BetH_diff12 with C''; auto.
    apply Ipsilateral_S_notline in H1. tauto. 
    apply Ips_Cof; auto. apply BetH_1_1; auto.
    apply Right_ColH1 with M; auto. 2: ColH_P.
    apply Cor_Theorem21 with M A C. n_ColH_P.
    apply Theorem18; try apply CongH_1_1; auto;
    try n_ColH_P.   
    apply MidPoint_cong with M. red; auto. red; auto.
    apply not_ColH in H as [?[]]. auto.  
    apply Right_ColH1 with A'; auto. 
    apply exc_Right; auto. ColH_P. } 
  assert(~ ColH M B'' A /\ ~ ColH M C'' A) as [].
  { pose proof H8. 
    apply BetH_diff_P in H16 as [?[]].
    pose proof H9. 
    apply BetH_diff_P in H19 as [?[]].
    split.
    apply ColH_n_ColH with B; auto.
    n_ColH_P. apply BetH_1_1; auto.
    apply ColH_n_ColH with C; auto.
    n_ColH_P. apply BetH_1_1; auto. }
  assert (BetH B'' A' B').
  { apply Heteromeral_S_BetH with A.
    2: ColH_P. apply exc_Heteromeral_S.
    apply Ipsilateral_Heteromeral_S with B.
    apply exc_Ipsilateral_S; auto.
    apply Heteromeral_S_ColH' with M; auto.
    apply exc_Heteromeral_S',BetH_Heteromeral_S.
    n_ColH_P. apply BetH_1_3; auto. }
  assert (BetH C'' A' C').
  { apply Heteromeral_S_BetH with A.
    2: ColH_P. apply exc_Heteromeral_S.
    apply Ipsilateral_Heteromeral_S with C.
    apply exc_Ipsilateral_S; auto.
    apply Heteromeral_S_ColH' with M; auto.
    apply exc_Heteromeral_S',BetH_Heteromeral_S.
    n_ColH_P. apply BetH_1_3; auto. }
  apply (Cor1_Theorem14 C'' A' B'' C') in H18; auto; 
  try (apply CongH_4_exc in H18; tauto).
  n_ColH_P.
Qed.


Lemma Per_move_aux : forall A B C A' B' C', Ipsilateral_S A A' B B' -> A'<>C'
  -> Right_angle B A A' 
  -> Right_angle A A' B' 
  -> Cof A A' C C' -> Right_angle C A A' 
  -> Right_angle B A C -> Right_angle B' A' C'.
Proof. 
  intros. assert(~ColH A A' C).
  { destruct H4. n_ColH_P. }
  apply Right_exists in H6 as [C''[]].
  apply Perp_flat with A C''; auto.
  apply exc_Right; auto.
  apply Cor_Theorem21 with B A C; auto.
  assert(~ColH B' A' C'').
  { apply exc_Ipsilateral_S in H7.
    apply Right_uncolh with A B C; try apply Ips_Cof; auto.
    apply Right_diff in H2; IST.
    destruct H6. n_ColH_P. destruct H5. auto. }
  n_ColH_P.
  eapply Conga_flat; eauto.
  destruct H5; auto. apply exc_Ipsilateral_S; auto.
  destruct H6. n_ColH_P. apply Ips_Cof in H7. 
  destruct H4. apply Cof_com with C; try Cof_P. n_ColH_P.
Qed.


Lemma Per_move_bis : forall A B C A' B' C', Cof A A' B B' -> A'<>C'
  -> Right_angle B A A' 
  -> Right_angle A A' B' 
  -> Cof A A' C C' -> Right_angle C A A' 
  -> Right_angle B A C -> Right_angle B' A' C'.
Proof. 
  intros. apply Is_or_He in H.
  2: destruct H1; n_ColH_P.
  2: destruct H2; n_ColH_P.
  destruct H.
  - eapply Per_move_aux; eauto.
  - assert(B'<>A').
    { apply different_Heteromeral_S in H. IST. }
    apply BetH_2 in H6 as [B''].
    assert(Ipsilateral_S A A' B B'').
    { apply Heteromeral_S_ComPoint with B'.
      apply exc_Heteromeral_S; auto.
      apply exc_Heteromeral_S',BetH_Heteromeral_S; auto.
      destruct H2. n_ColH_P. }
    apply Right_B with B''.
    eapply Per_move_aux; eauto.
    apply exc_Right,Right_B with B'; auto.
    apply exc_Right. auto. apply BetH_1_3; auto.
Qed.



Lemma uncolh_unIncid : forall A B C l, ~ ColH A B C
  -> Incid A l -> Incid B l -> ~Incid C l.
Proof.
  intros. intro. apply H. exists l; auto.
Qed.

Lemma Per_move : forall A B C P Q P' Q', ~ColH A B C
   -> Cof A B C Q -> Cof A B C Q' -> Cof Q Q' P P'
  -> (forall D, D<>Q -> Cof A B C D -> Right_angle P Q D)
  -> Right_angle P' Q' Q
  -> (forall D, D<>Q' -> Cof A B C D -> Right_angle P' Q' D).
Proof. 
  intros. destruct (classic (ColH Q Q' D)).
  - apply exc_Right. apply Right_ColH1 with Q; auto. 
    apply exc_Right; auto. ColH_P. 
 - pose proof H as H'. 
   apply Incid_4_1 in H as [f[]].
   assert(Incid_P_F D f /\ Incid_P_F Q f /\ Incid_P_F Q' f).
   { repeat split; apply Cof_Incid with A B C; try tauto. }
   destruct (Right_exists Q' Q D) as [C'[]]; auto.
   n_ColH_P. apply Ips_Cof in H11.
   assert(Incid_P_F C' f).
   { apply Cof_Incid with Q Q' D; try tauto. Cof_P. }
   apply Per_move_bis with Q P C'; auto.
   apply H3; auto.
   apply not_ColH in H7. IST.
   apply exc_Right; auto. Cof_P.
   apply exc_Right; auto.
   apply H3; auto. 
   apply Right_diff in H10. IST.
   exists f. tauto.
Qed.

Lemma BetH_CongaH_Right : forall A B C D,
  ~ColH A B D -> BetH A B C ->
  CongaH A B D C B D -> Right_angle A B D.
Proof.
  intros. apply exc_Right.
  split. n_ColH_P.
  intros. apply CongH_4_exc.
  pose proof H0 as H0'.
  apply BetH_1_3 in H0. apply BetH_1_3 in H2.
  apply (Heteromeral_Heteromeral_P C) in H2; auto.
  apply CongH_4_CongaH5 with C; auto.
  apply BetH_1_1 in H0'. apply BetH_diff_P in H0. 
  apply ColH_n_ColH with (C:=D) in H0' as []; auto; try IST.
  n_ColH_P. 
Qed.

(* Lemma Cof_uncof : forall A B P f, Incid_P_F A f 
  -> Incid_P_F B f -> ~ Incid_P_F P f -> A<>B
  -> ~ ColH A B P.
Proof.
  intros. intro. apply H1. apply ColH_F with A B; auto.
Qed.
 *)
(* 过平面外一点可作平面的垂线 *)

Lemma Per_flat_exists : forall A B C P, ~Cof A B C P
  -> exists D, Cof A B C D /\ forall E, Cof A B C E 
     -> E<>D -> Right_angle E D P.
Proof.
  intros. pose proof H as H'. 
  apply uncof_uncolh in H' as [?[HACP [HBCP HABC]]].
  assert(A<>B). { apply not_ColH in H0. tauto. }
  pose proof H1 as H1'.
  apply Incid_1 in H1 as [l[]]. clear H2. spliter.
  assert(~Incid P l /\ ~Incid C l) as []. 
  { split; apply uncolh_unIncid with A B; auto.  }  
  destruct (Right_exists' l P) as [D0[Q[]]]; auto.
  spliter.
  assert(Q<>D0) as HD0'. { apply Right_diff in H5. tauto. }
  assert(~ColH Q D0 C). { apply unColH_t with l; auto. }
  destruct (Right_exists Q D0 C) as [D1[]]; auto.
  pose proof HABC. apply Incid_4_1 in H11 as [f[]].
  assert(Incid_L_F l f). { apply Incid_6 with A B; tauto. }
  assert(Incid_P_F D0 f /\ Incid_P_F Q f) as [].
  { split; apply H13; auto. }
  assert(Incid_P_F D1 f). { 
  apply Ips_Cof in H10 as [f0].
  assert(f0=f). apply flat_eq  with Q D0 C; tauto.
  subst. tauto. }
  destruct (classic (Right_angle P D0 D1)).
  - exists D0. split. 
    exists f; tauto.
    intros. apply exc_Right, Perp_flat with Q D1; auto.
    apply exc_Right; auto. 
    apply Ipsilateral_S_notline in H10 as [].
    n_ColH_P. exists f. repeat split; auto.
    destruct H18. assert (f=x). apply flat_eq with A B C; tauto.
    subst. tauto.
  - assert(~Incid_P_F P f) as Hnf. {
    intro. apply H. exists f. repeat split; try tauto. } 
    assert(D0<>D1) as HDD1. { apply Right_diff in H9. tauto. }
    assert(~ColH D0 D1 P). { apply Cof_uncof with f; auto. }
    pose proof HDD1 as HDD1'.
    apply Incid_1 in HDD1 as [l0[]]. clear H20.
    destruct (Right_exists' l0 P) as [D[D'[]]].
    apply uncolh_unIncid with D0 D1; tauto.
    assert(D0<>D) as HD0D. { intro. subst D.
    apply H17. apply exc_Right,Right_ColH1 with D'; 
    auto. exists l0; tauto. } 
    assert(Right_angle D D0 Q) as HR.
    { apply Right_ColH1 with D1; auto.
      apply exc_Right; auto. exists l0; tauto. }
    assert(Incid_L_F l0 f). { apply Incid_6 with D0 D1; tauto. }  
    assert(Incid_P_F D f) as HDf.
    { apply H22. tauto. }
    assert(~Incid D1 l). { apply uncolh_unIncid with D0 Q; auto.
    destruct H9. n_ColH_P. }
    assert(~Incid D l). { intro. apply H23.
    apply ColH_Incid with D D0; auto. exists l0; tauto. }
    assert(~ColH D A P) as HDAP.
    { apply Cof_uncof with f; auto. IST.  }
    exists D. split.
    exists f. repeat split; tauto.
    intros. assert(Incid_P_F E f).
    { destruct H25. 
      assert(x=f). apply flat_eq with A B C; tauto.
      subst. tauto. } 
    assert(Right_angle P D D0).
    { apply exc_Right; auto.
      apply Right_ColH1 with D'; auto. exists l0; tauto. }
    apply exc_Right.
    apply Perp_flat with D0 Q; auto.
    2: destruct HR; n_ColH_P.
    2: exists f; repeat split; tauto.
    assert(Q<>D). apply Right_diff in HR. IST.
    apply MidPoint_construct in H29 as [Q'[]].
    assert (Incid_P_F Q' f).
    { apply ColH_F with Q D; auto. 
      apply BetH_diff12 with Q'; auto.
      apply BetH_1_1; auto. }
    apply Per_Mid with Q'; unfold MidPoint; auto.
    assert(~ColH D Q P). apply Cof_uncof with f; auto.
    IST. n_ColH_P.
    assert(~ColH D Q' P). { apply Cof_uncof with f; auto.
    apply BetH_diff23 with Q; auto. }
    apply MidPoint_construct in HD0D as [D0'[]].
    assert(~ColH D0 P Q).  
    destruct H5. n_ColH_P. 
    assert (Incid_P_F D0' f).
    { apply ColH_F with D0 D; auto. 
      apply BetH_diff12 with D0'; auto.
      apply BetH_1_1; auto. }
    assert(~ ColH D0' Q' P).
    { apply Cof_uncof with f; auto.
      apply BetH_diff with D0 Q D; unfold MidPoint; auto. }
    apply Theorem12 with D0 D0'; auto. 
    n_ColH_P. apply CongH_1_1. apply Mid_Per with D; unfold MidPoint; auto.
    apply MidPoint_cong with D; unfold MidPoint; auto.  
    apply Theorem21. apply exc_Right; auto.
    assert(P<>D). IST.
    apply MidPoint_construct in H38 as [P'[]].
    assert(~Incid_P_F P' f). { 
    intro. apply Hnf. apply ColH_F with D P'; try tauto.
    apply BetH_diff23 with P; auto.
    apply BetH_1_1 in H38. ColH_P. }
    assert(~ColH Q D0 P').
    { apply Cof_uncof with f; tauto. }
    apply Cor_Theorem21 with P' D0 Q. n_ColH_P.   
    apply Midpoint_Conga with D.
    n_ColH_P. apply exc_MidPoint; red; auto.
    red. auto. red. auto.
    apply exc_Right.
    apply Perp_flat with P D; auto.
    apply exc_Right. auto.
    destruct H28. n_ColH_P. IST.
    apply ColH_cof. apply BetH_1_1; auto.
Qed.


(* Lemma exists_diff_f : forall A f, Incid_P_F A f ->
  exists B, A<>B /\ Incid_P_F B f.
Proof.
  intros. destruct (classic (Incid_L_F l0 f)).
  - pose proof (Incid_3_1 l0) as [B[C[?[]]]].
    destruct (classic (A=B)).
    exists C. subst. auto.
    exists B. auto.
  - destruct (classic (Incid A l0)).
    + pose proof (outline l0) as [B].
      pose proof (Theorem2_1 l0 B) as [f1[]]; auto.
      assert(f<>f1). { intro. subst. tauto. }
      apply (Incid_7 A f f1) in H as [B0]; auto.
      exists B0. tauto. destruct H3. auto.
    + pose proof (Theorem2_1 l0 A) as [f1[]]; auto.
      assert(f<>f1). { intro. subst. tauto. }
      apply (Incid_7 A f f1) in H as [B0]; auto.
      exists B0. tauto. tauto.
Qed.
 *)

Lemma unIncid_uncof : forall A B C D f, ~ ColH A B C
  -> Incid_P_F A f -> Incid_P_F B f -> Incid_P_F C f
  -> ~ Incid_P_F D f -> ~ Cof A B C D.
Proof.
  intros. intros [x].
  assert(f=x). apply flat_eq with A B C; tauto.
  apply H3. subst x. tauto.
Qed.



Lemma uncolh_exists_uncof : forall A B C, ~ ColH A B C 
  -> exists P, ~ Cof A B C P.
Proof.
  intros. destruct Incid_8 as [A0[B0[C0[D]]]].
  pose proof H. 
  apply Incid_4_1 in H as [f[]].
  destruct (classic (Incid_P_F A0 f)).
  destruct (classic (Incid_P_F B0 f)).
  destruct (classic (Incid_P_F C0 f)).
  destruct (classic (Incid_P_F D f)).
  destruct H0.
  exists f. auto. 
  exists D. apply unIncid_uncof with f; tauto.
  exists C0. apply unIncid_uncof with f; tauto.
  exists B0. apply unIncid_uncof with f; tauto.
  exists A0. apply unIncid_uncof with f; tauto.
Qed.

                                                                       
Lemma Cof_ColH_Cof : forall A B C P Q D, ~ ColH A B C -> P<>Q
  -> Cof A B C P -> Cof A B C Q -> ColH P Q D -> Cof A B C D.
Proof.
  intros. destruct H1,H2. exists x.
  repeat split; try tauto.
  apply ColH_F with P Q; try tauto.
  assert(x=x0). { apply flat_eq with A B C; tauto. } 
  rewrite H4; tauto.
Qed. 

Lemma Cof_congH : forall x y, CongH_g x y 
  -> (exists f, forall A, In A (@g_fun x) -> Incid_P_F A f)
  -> (forall A B C D, In A (@g_fun y) 
    -> In B (@g_fun y) -> In C (@g_fun y) -> In D (@g_fun y) 
    -> Cof A B C D).
Proof.
  intros. apply In_nth with (d:=dP) in H1,H2,H3,H4.
  destruct H1,H2,H3,H4. spliter.
  rewrite <- H8, <- H7, <- H6, <- H5.
  apply Cof_ConHg with x; auto; destruct H; try rewrite H; auto.
  destruct H0 as [f].
  exists f; repeat split; apply H0; 
  apply nth_In; try rewrite H; auto. 
Qed.

Lemma L3_T29 : forall x y P f, CongH_g x y -> (forall Q, In Q (@g_fun x) -> P<>Q)
  -> (forall A, In A (@g_fun x) -> Incid_P_F A f)
  -> ~ Incid_P_F P f
  -> (exists A B C, In A (@g_fun x) /\ In B (@g_fun x)/\ In C (@g_fun x) /\ ~ColH A B C)
  -> exists P', (forall n m, n<>m -> n<length ((@g_fun y)++[P']) 
     -> m < length ((@g_fun y)++[P'])
     -> nth n ((@g_fun y)++[P']) dP <> nth m ((@g_fun y)++[P']) dP) 
     /\ CongH_L ((@g_fun x)++[P]) ((@g_fun y)++[P']).
Proof.
  intros.
  destruct H3 as [A[B[C[?[?[]]]]]].
  assert(~ Cof A B C P).
  { apply unIncid_uncof with f; auto. } 
  pose proof H as H'. destruct H.
  assert(forall A B C D, In A (@g_fun y) 
    -> In B (@g_fun y) -> In C (@g_fun y) -> In D (@g_fun y)
    -> Cof A B C D).
  { intros. apply Cof_congH with x y; auto. 
    exists f; auto. }
  pose proof H3 as H3'. pose proof H4 as H4'.
  pose proof H5 as H5'.
  apply In_nth with (d:=dP) in H3,H4,H5.
  destruct H3,H4,H5. spliter.
  set (nth x0 (@g_fun y) dP) as A'.
  set (nth x1 (@g_fun y) dP) as B'.
  set (nth x2 (@g_fun y) dP) as C'.
  pose proof H6. apply not_ColH in H14. spliter.
  assert(x0<>x1/\x0<>x2/\x1<>x2).
  { repeat split; IST. } spliter.
  assert(diff_th A' B' C'). { repeat split; 
  apply g_noteq; try rewrite <-H; auto. }
  apply H8 in H17,H18,H19; auto.
  assert(~ColH A' B' C'). 
  { apply Cong_uncolh with A B C; auto;
    try rewrite <- H10; try rewrite <- H12; try rewrite <- H11; auto. } 
  pose proof H7 as H7'. apply Per_flat_exists in H7 as [D[]].
  assert(D<>P) as HDP. { IST. }
  destruct (uncolh_exists_uncof A' B' C') as [Q]; auto.
  pose proof H23 as H23'. 
  apply Per_flat_exists in H23 as [Q'[]].
  pose proof H21.
  apply Incid_4_1 in H25 as [f'[H25']].
  clear H25.
  assert(Incid_P_F Q' f') as HQ'.
  { apply Cof_Incid with A' B' C'; try tauto. }
  assert(~Incid_P_F Q f') as HQ.
  { apply uncof_unIncid with A' B' C'; try tauto. }
  destruct (classic (In D (@g_fun x))).
  - apply In_nth with (d:=dP) in H25 as [n[]].
    set (nth n (@g_fun y) dP) as D'.
    assert(Cof A' B' C' D'). {
    apply H9; apply nth_In; try rewrite <- H; auto. }
    assert(D'<>Q). { IST. }
    assert(Incid_P_F D' f') as HD'.
    {  apply Cof_Incid with A' B' C'; try tauto. }
    destruct (classic (Q'=D')).
    + subst Q'. destruct (CongH_1 D P D' Q) as [P'[]]; auto.
      assert(~Incid_P_F P' f') as HP'.
      { red in H29. apply uncof_cof_uncolh with D' Q; auto.
        spliter. ColH_P. IST. }
      assert(forall A, In A (@g_fun y) -> P'<>A).
      { intros. intro. subst A0.
        apply H23'. red in H29. 
        apply Cof_ColH_Cof with P' D'; try tauto.
        apply H9; auto; 
        apply nth_In; rewrite <- H; auto. }
      exists P'. split. intros. 
      apply gr_noteq'; auto. apply g_noteq. 
      apply CongH_L_eq; auto. apply g_noteq.
      intros. destruct (classic (n=n0)). 
      rewrite <- H33. rewrite H26; auto.
      apply Theorem12 with D D'; auto.
      intro. apply H7'.
      apply Cof_ColH_Cof with D (nth n0 (@g_fun x) dP); auto.
      rewrite <- H26. apply g_noteq; auto.
      exists f. repeat split; apply H1; auto. 
      apply nth_In; try rewrite <- H; auto.
      apply Cof_uncof with f'; auto.
      apply Cof_Incid with A' B' C'; try tauto.
      apply H9; apply nth_In; try rewrite <- H; auto.
      apply g_noteq; try rewrite <- H; auto.
      rewrite <- H26. apply H8; auto.
      apply Theorem21. apply H22.
      exists f. repeat split; apply H1; auto.
      apply nth_In; try rewrite <- H; auto. 
      rewrite <- H26. apply g_noteq; auto.
      apply Right_Isp with Q. apply H24. 
      apply H9; try apply nth_In; try rewrite <- H; auto.
      apply g_noteq; try rewrite <- H; auto.
      apply exc_Ipsilateral_P; auto.
    + destruct (Right_exists Q' D' Q) as [P0[]].
      apply Cof_uncof with f'; auto.
      destruct (CongH_1 D P D' P0) as [P'[]]; auto.
      apply Right_diff in H30. IST.
      assert(~Incid_P_F P' f') as HP'.
      { intro. apply HQ. apply Ips_Cof in H31 as [].
      assert(x3=f'). apply flat_eq with Q' D' P0; try tauto.
      destruct H30; auto. red in H32. apply ColH_F with P' D'; try tauto.
      subst x3. tauto. }
      assert(forall A, In A (@g_fun y) -> P'<>A).
      { intros. assert(Incid_P_F A0 f').
        apply Cof_Incid with A' B' C'; try tauto.
        apply H9; try apply nth_In; try rewrite <- H; auto.
        intro. subst A0. tauto. }
      exists P'. split. intros. apply gr_noteq'; auto. apply g_noteq. 
      apply CongH_L_eq; auto. apply g_noteq.
      intros. destruct (classic (n=n0)). 
      rewrite <- H36. rewrite H26; auto.
      apply Theorem12 with D D'; auto.
      intro. apply H7'.
    apply Cof_ColH_Cof with D (nth n0 (@g_fun x) dP); auto.
    rewrite <- H26. apply g_noteq; auto.
    exists f. repeat split; apply H1; auto. 
    apply nth_In; try rewrite <- H; auto.
    apply Cof_uncof with f'; auto.
    apply Cof_Incid with A' B' C'; try tauto.
    apply H9; apply nth_In; try rewrite <- H; auto.
    apply g_noteq; try rewrite <- H; auto.
    rewrite <- H26. apply H8; auto.
    apply Theorem21. apply H22.
    exists f. repeat split; apply H1; auto.
    apply nth_In; try rewrite <- H; auto. 
    rewrite <- H26. apply g_noteq; auto.
    apply exc_Right. apply Per_move with A' B' C' Q Q'; auto.
    apply Ips_Cof in H31. red in H32.
    assert(Cof Q' Q D' P').
    apply Cof_ColH with P0. IST. Cof_P. 
    spliter. ColH_P. Cof_P. 
    intros. apply exc_Right. apply H24; auto.
    red in H32. apply Right_ColH1 with P0. apply exc_Right; auto. 
    spliter. ColH_P. IST. apply g_noteq; try rewrite <- H; auto.
    apply H9; try apply nth_In; try rewrite <- H; auto.
  - destruct (L1_T29 x y D) as [D'[]]; auto.
    intros. IST. exists A,B,C; repeat split; auto.
    destruct H26.
    assert(forall n m , n <> m
     -> n < length ((@g_fun x) ++ [D]) 
     -> m < length ((@g_fun x) ++ [D]) 
     -> nth n ((@g_fun x) ++ [D]) dP <> nth m ((@g_fun x) ++ [D]) dP).
    { apply gr_noteq'. apply g_noteq. intros. IST. }
    set (Build_graph ((@g_fun x)++[D]) H29) as x'. 
    set (Build_graph ((@g_fun y)++[D']) H26) as y'.
   assert(A'=nth x0 (@g_fun y') dP /\ B'=nth x1 (@g_fun y') dP
      /\ C'=nth x2 (@g_fun y') dP ).
    { repeat split; replace (@g_fun y') with ((@g_fun y)++[D']); auto;
      rewrite app_nth1; try rewrite <- H; auto. }
     assert(A=nth x0 ((@g_fun x)++[D]) dP /\ B=nth x1 ((@g_fun x)++[D]) dP
      /\ C=nth x2 ((@g_fun x)++[D]) dP ).
    { repeat split; rewrite app_nth1; auto. }
    assert(D'=nth (length (@g_fun y)) (@g_fun y') dP 
     /\ D=nth (length (@g_fun x)) ((@g_fun x)++[D]) dP).
    { split; replace (@g_fun y') with ((@g_fun y)++[D']); 
      try rewrite nth_middle; auto. }
    spliter. rewrite <- H in H32. 
    assert(Cof A' B' C' D'). { rewrite H32,H30,H36,H37. 
    apply Cof_ConHg with x'; auto;
    replace (@g_fun x') with ((@g_fun x)++[D]); try rewrite last_length; auto.
    rewrite H; auto. rewrite <- H31,<- H34,<- H35. rewrite <- H, <- H33. auto. }
    assert(D'<>Q). { intro. apply HQ. subst Q. 
    apply Cof_Incid with A' B' C'; try tauto. }
    destruct (classic (Q'=D')).
    subst Q'. destruct (CongH_1 D P D' Q) as [P'[]]; auto.
    assert(forall A, In A (@g_fun y) -> P'<>A).
    { intros. intro. subst A0. red in H43. apply H23'.
      apply Cof_ColH_Cof with P' D'; try tauto.
      apply H9; auto; 
      apply nth_In; rewrite <- H; auto. }
    exists P'. split. intros. apply gr_noteq'; auto. apply g_noteq. 
    apply CongH_L_eq; auto. apply g_noteq.
    intros. 
    apply Theorem12 with D D'; auto.
    apply uncolh_uncof_uncolh with A B C; auto.
    intro. subst D. apply H25. apply nth_In; auto.
    exists f. repeat split; apply H1; auto.
    apply nth_In; try rewrite <- H; auto.
    apply uncolh_uncof_uncolh with A' B' C'; auto.
    apply gr_noteq'_eq with (@g_fun y); auto.
    apply nth_In; rewrite <- H; auto.
    apply H9; try apply nth_In; try rewrite <- H; auto.
    intro. apply H23'. red in H43. 
    apply Cof_ColH_Cof with P' D'; try tauto. 
    rewrite H32,H33.
    replace (nth n (@g_fun x) dP) with (nth n ((@g_fun x)++[D]) dP).
    2: rewrite app_nth1; auto.
    replace (nth n (@g_fun y) dP) with (nth n ((@g_fun y)++[D']) dP).
    2: rewrite app_nth1; try rewrite <- H; auto.
    destruct H28 as [?[]]. apply H47; try lia; rewrite last_length; lia. 
    apply Theorem21. apply H22.
    exists f. repeat split; apply H1; auto. 
    apply nth_In; try rewrite <- H; auto. intro.
    subst D. apply H25,nth_In; auto.
    apply Right_Isp with Q. apply H24. 
    apply H9; try apply nth_In; try rewrite <- H; auto.
    rewrite H32. replace (nth n (@g_fun y) dP) with (nth n ((@g_fun y)++[D']) dP).
    2: rewrite app_nth1; try rewrite <- H; auto.
    apply H26; try lia; rewrite last_length; try rewrite <-H; auto.
    apply exc_Ipsilateral_P; auto.
    destruct (Right_exists Q' D' Q) as [P0[]].
    apply uncolh_uncof_uncolh with A' B' C'; auto.
    destruct (CongH_1 D P D' P0) as [P'[]]; auto.
    apply Right_diff in H44. tauto.
    assert(~Incid_P_F P' f') as HP'.
    { intro. assert(Incid_P_F D' f').
      apply Cof_Incid with A' B' C'; auto.
      apply HQ. apply Ips_Cof in H45 as []. red in H46.
      assert(x3=f'). apply flat_eq with Q' D' P0; try tauto.
      destruct H44; auto. 
      apply ColH_F with P' D'; try tauto.
      subst x3. tauto. }
    assert(forall A, In A (@g_fun y) -> P'<>A).
    { intros. intro. subst A0.
      apply HP'. apply Cof_Incid with A' B' C'; auto. 
      apply H9; auto; apply nth_In; rewrite <- H; auto. }
    exists P'. split. intros. apply gr_noteq'; auto. apply g_noteq. 
    apply CongH_L_eq; auto. apply g_noteq.
    intros. 
    apply Theorem12 with D D'; auto.
    apply uncolh_uncof_uncolh with A B C; auto.
    intro. subst D. apply H25. apply nth_In; auto.
    exists f. repeat split; apply H1; auto.
    apply nth_In; try rewrite <- H; auto.
    apply uncolh_uncof_uncolh with A' B' C'; auto.
    apply gr_noteq'_eq with (@g_fun y); auto.
    apply nth_In; rewrite <- H; auto.
    apply H9; try apply nth_In; try rewrite <- H; auto.
    intro. apply HP'. apply Cof_Incid with A' B' C'; auto.
    rewrite H32,H33.
    replace (nth n (@g_fun x) dP) with (nth n ((@g_fun x)++[D]) dP).
    2: rewrite app_nth1; auto.
    replace (nth n (@g_fun y) dP) with (nth n ((@g_fun y)++[D']) dP).
    2: rewrite app_nth1; try rewrite <- H; auto.
    destruct H28 as [?[]]. apply H50; try lia; rewrite last_length; lia.
    apply Theorem21. apply H22. 
    exists f. repeat split; apply H1; auto. 
    apply nth_In; try rewrite <- H; auto. intro.
    subst D. apply H25,nth_In; auto.
    apply Right_Isp with P0. apply exc_Right. 
    apply Per_move with A' B' C' Q Q'; auto.
    apply Ips_Cof in H45. Cof_P.
    intros. apply exc_Right. apply H24; auto.
    apply exc_Right; auto. 
    rewrite H32. replace (nth n (@g_fun y) dP) with (nth n ((@g_fun y)++[D']) dP).
    2: rewrite app_nth1; try rewrite <- H; auto.
    apply H26; try lia; rewrite last_length; try rewrite <-H; auto.
    apply H9; try apply nth_In; try rewrite <- H; auto.
    apply exc_Ipsilateral_P; auto.   
Qed.

Lemma  forall_exists : forall L,
  (forall n m, n<>m -> n < length L ->
   m < length L ->
   (nth n L dP) <> (nth m L dP))
  -> ~ (exists A B C D : Point, In A L /\ In B L 
     /\ In C L /\ In D L /\ ~ Cof A B C D)
  -> exists f, forall A, In A L -> Incid_P_F A f.
Proof.
  intros.
  destruct (classic (exists A B C, 
  In A L /\ In B L /\ In C L /\ ~ColH A B C)).
  - pose proof H1 as H0'. 
    destruct H1 as [A[B[C]]].
    spliter. pose proof H4.
    apply Incid_4_1 in H4 as [f[]].
    exists f. 
    intros. apply not_not. intro.
    apply H0. exists A,B,C,A0.
    repeat split; auto. 
    apply unIncid_uncof with f; tauto.
  - destruct (classic (length L = 0)).
    assert(L=[]). { apply length_zero_iff_nil; auto. }
    rewrite H3 in *. destruct (l_existsf l0) as [f1].
    exists f1. intros. destruct H5. 
    destruct (classic (length L = 1)).
    set (nth 0 L dP) as A.
    destruct (Cof_triv A).
    exists x. intros. 
    apply In_nth with (d:=dP) in H5 as [n[]].
    assert(n=0). lia.
    subst n. subst A0; tauto.
    set (nth 0 L dP) as A.
    set (nth 1 L dP) as B.
    assert(A<>B). apply H; auto; lia.
    destruct (Cof_1 A B) as [f].
    exists f. intros.
    apply ColH_F with A B; try tauto.
    apply not_not. intro. apply H1.
    exists A,B,A0. repeat split; auto; apply nth_In; lia.
Qed.


Theorem Thorem29_1 : forall x y P, CongH_g x y
  -> (forall Q, In Q (@g_fun x) -> P<>Q)
  ->  exists P', (forall n m, n<>m -> n<length ((@g_fun y)++[P']) 
     -> m < length ((@g_fun y)++[P'])
     -> nth n ((@g_fun y)++[P']) dP <> nth m ((@g_fun y)++[P']) dP) 
     /\ CongH_L ((@g_fun x)++[P]) ((@g_fun y)++[P']).
Proof.
  intros. destruct (classic (exists A B C, In A (@g_fun x)
   /\ In B (@g_fun x) /\ In C (@g_fun x)
   /\ ~ ColH A B C /\ Cof A B C P)).
  - destruct (L1_T29 x y P) as [P'[]]; auto.
     exists P'; auto.
  - destruct (classic (exists A B C D, 
     In A (@g_fun x) /\ In B (@g_fun x)/\ In C (@g_fun x) 
     /\ In D (@g_fun x) /\ ~ Cof A B C D)).
    + destruct (L2_T29 x y P) as [P'[]]; auto.
      exists P'; auto.
    + apply forall_exists in H2; auto.
      2: apply g_noteq. 
      destruct (classic (exists A B C, 
      In A (@g_fun x) /\ In B (@g_fun x)/\ In C (@g_fun x) /\ ~ColH A B C)).
      * destruct H2. 
        apply L3_T29 with x0; auto.
        destruct H3 as [A[B[C]]].
        intro. apply H1. exists A,B,C.
        repeat split; try tauto. exists x0.
        repeat split; auto; apply H2; tauto.
      * set (Build_graph_f (@g_fun x) H2 (@g_noteq x)) as x1.
        assert (forall A B C D, In A (@g_fun y) 
        -> In B (@g_fun y) -> In C (@g_fun y) -> In D (@g_fun y) 
        -> Cof A B C D).  apply Cof_congH with x; auto.
        assert(exists f, forall A : Point, In A (@g_fun y) -> Incid_P_F A f).
        apply forall_exists. apply g_noteq.     
        intro. destruct H5 as [A[B[C[D]]]].
        spliter. apply H9. apply H4; auto.
        set (Build_graph_f (@g_fun y) H5 (@g_noteq y)) as y1.
        destruct H. 
        destruct (Theorem28_1 x1 y1 P) as [P']; auto.
        red. auto. red; auto. intros.
        assert(Cof P A B C). apply ColH_cof.
        apply not_not. intro. apply H3. exists A,B,C. auto. Cof_P.
        exists P'. tauto.
Qed.

Theorem Thorem29_2 : forall x y P, CongH_g x y
  -> (forall Q, In Q (@g_fun x) -> P<>Q)
  -> (exists A B C D, In A (@g_fun x) /\ In B (@g_fun x) /\ In C (@g_fun x) /\
     In D (@g_fun x) /\ ~ Cof A B C D)
  ->  exists! P', (forall n m, n<>m -> n<length ((@g_fun y)++[P']) 
     -> m < length ((@g_fun y)++[P'])
     -> nth n ((@g_fun y)++[P']) dP <> nth m ((@g_fun y)++[P']) dP) 
     /\ CongH_L ((@g_fun x)++[P]) ((@g_fun y)++[P']).   
Proof.
  intros. destruct (classic (exists A B C, In A (@g_fun x) /\ 
  In B (@g_fun x) /\ In C (@g_fun x) /\ ~ ColH A B C /\ Cof A B C P)).
  - apply L1_T29; auto.
  - apply L2_T29; auto.
Qed.       


       
    
