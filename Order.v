
(* 排中律 *)
Axiom classicT : forall P:Prop, {P} + {~ P}.

Proposition classic : forall P, P \/ ~ P. 
Proof. 
  intros. destruct (classicT P); auto. 
Qed.

Lemma not_or_and : forall P Q, ~ (P \/ Q)<-> ~ P /\ ~ Q.
Proof. tauto. Qed.

Lemma not_and_or : forall P Q, ~ (P /\ Q)<-> (~ P) \/ ~ Q.
Proof.
  intros; destruct (classic P); tauto.
Qed.

Lemma not_not : forall P, ~~ P -> P.
Proof. 
  intros. destruct (classic P); tauto. 
Qed.



(* 选择公理 *)
Axiom constructive_indefinition_descripption :
  forall {A : Type} {P: A -> Prop}, 
  (exists x, P x) -> { x : A | P x }.

Definition Cid {A : Type} {P : A -> Prop} (l:exists x, P x) :=
  constructive_indefinition_descripption l.

Ltac IST := intro; subst; tauto. 

(* 《几何基础》 *)

Parameter Point Line Plane : Set.

(* incidence relatios *)
Parameter Incid : Point -> Line -> Prop.
Parameter Incid_P_F : Point -> Plane -> Prop.
Definition Incid_L_F (l: Line) (f:Plane) : Prop := 
  forall A, Incid A l -> Incid_P_F A f.

(* Axioms of Incidence *)

Definition ColH (A B C:Point) : Prop :=
  exists l, Incid A l /\ Incid B l /\ Incid C l.

Definition Cof A B C D := exists f, Incid_P_F A f /\ 
  Incid_P_F B f /\ Incid_P_F C f /\ Incid_P_F D f.

Axiom Incid_1 : forall A B, A<>B -> 
  exists! l, Incid A l /\ Incid B l.

Axiom Incid_3_1 : forall l, exists A B, 
   A<>B /\ Incid A l /\ Incid B l.

Axiom Incid_3_2: exists A B C, ~ ColH A B C.

Axiom Incid_4_1: forall A B C, ~ ColH A B C ->
  exists! f, Incid_P_F A f /\ 
  Incid_P_F B f /\ Incid_P_F C f.

Axiom Incid_4_2: forall f, exists A, Incid_P_F A f.

Axiom Incid_6 : forall l f A B, A<>B -> 
  Incid A l -> Incid B l -> 
  Incid_P_F A f -> Incid_P_F B f -> Incid_L_F l f.

Axiom Incid_7 : forall A f1 f2, f1<>f2 -> 
  Incid_P_F A f1 -> Incid_P_F A f2 ->
    exists B, A<>B /\ Incid_P_F B f1 /\ Incid_P_F B f2.

Axiom Incid_8 : exists A B C D,  ~ Cof A B C D.


(* 关于ColH Cof 的性质 *)

Ltac ColH_P := match goal with H: ColH ?A ?B ?C |- _ =>
  destruct H as [lt]; exists lt; tauto end.

Ltac n_ColH_P := match goal with H: ~ ColH ?A ?B ?C |- _ =>
  intro; apply H; ColH_P end.

Ltac Cof_P := match goal with H: Cof ?A ?B ?C ?D |- _ =>
  destruct H as [lt]; exists lt; tauto end.

Ltac n_Cof_P := match goal with H: ~Cof ?A ?B ?C ?D |- _ =>
  intro; apply H; Cof_P end. 

Goal forall A B C, ColH A B C -> ColH B A C.
Proof. intros. ColH_P. Qed.

Goal forall A B C, ~ ColH A B C -> ~ ColH B A C.
Proof. intros. n_ColH_P. Qed.

Goal forall A B C D, Cof A B C D -> Cof B A C D.
Proof. intros. Cof_P. Qed.

Goal forall A B C D, ~ Cof A B C D -> ~ Cof B A C D.
Proof. intros. n_Cof_P. Qed.

Parameter l0 : Line.

Corollary P_existsl : forall A, exists l, Incid A l.
Proof.
  intros. destruct (classic (Incid A l0)).
  - exists l0. auto.
  - pose proof (Incid_3_1 l0) as [P[Q]].
    destruct (classic(A=P)). subst. tauto.
    apply Incid_1 in H1 as [l'[]]. exists l'. tauto.
Qed.  

Corollary ColH_tP : forall A B, ColH A A B.
Proof.
  intros. destruct (classic(A=B)).
  - subst. pose proof (P_existsl B) as [l].
    exists l; tauto. 
  - apply Incid_1 in H as [l[]].
    exists l. tauto.
Qed.

Corollary not_ColH : forall A B C, ~ ColH A B C 
  -> A<>B /\ A<>C /\ B<>C.
Proof.
  intros; repeat(split); intro;
  subst. pose proof (ColH_tP B C). tauto.
  pose proof (ColH_tP B C). apply H. ColH_P. 
  pose proof (ColH_tP C A). apply H. ColH_P. 
Qed.


 
(* 如何只从公理推出定理1和定理2所列举的五个命题 *)

(* 定理一 *)

(* 不在论文中展示  *)
Corollary line_eq : forall A B l1 l2, A<>B 
  -> Incid A l1 -> Incid B l1
  -> Incid A l2 -> Incid B l2 
  -> l1=l2.
Proof.
  intros. apply Incid_1 in H as [l[]].
  assert (l=l1). { apply H4. auto. }
  assert (l=l2). { apply H4. auto. }
  subst. auto.
Qed.

(* 一平面上的两直线或有一公共点，或无公共点 *)

(* 证明：根据排中律，两直线要么有一公共点A，要么无公共点，无公共点时，命题显然成立，
有一公共点A时，我们通过反证法证明这公共点使唯一的，即假设还有和A不相等的公共点B，
则根据I2,两直线相等，假设不成立，命题得证。 *)

Theorem Theorem1_1 : forall l1 l2, l1<>l2 -> 
  (exists! A, Incid A l1 /\ Incid A l2) \/ 
  ~ (exists A, Incid A l1 /\ Incid A l2).
Proof.
  intros. destruct (classic (exists A, 
  Incid A l1 /\ Incid A l2)); auto.
  left. destruct H0 as [A HA].
  exists A. split; auto. intros B HB.
  destruct (classic (A=B)); auto.
  apply (line_eq A B l1 l2) in H0; tauto.
Qed.


(* 两平面或无公共点，或有一公共直线，无公共直线时无公共点 *)

(* 引理不在论文中展示  *)
Lemma n_common_point : forall l l', 
  l <> l' -> exists A, Incid A l' /\ ~ Incid A l.
Proof. 
  intros. destruct (Incid_3_1 l) as [A [B []]]. 
  destruct (Incid_3_1 l') as [C [D []]].
  destruct (classic (Incid C l /\ Incid D l)).
  - destruct H. 
    eapply line_eq; eauto; tauto.
  - apply not_and_or in H4 as [].
    + exists C. tauto.
    + exists D. tauto.
Qed.

Lemma unColH_t : forall A B C l,
  A<>B -> Incid A l -> Incid B l -> ~ Incid C l -> ~ ColH A B C.
Proof.
  intros. intro. destruct H3.
  apply (line_eq A B l x) in H; try tauto.
  subst. tauto. 
Qed.


(* 证明：根据排中律，两平面要么有一公共点A，要么无公共点，无公共点时，命题显然成立，
有一公共点A时,根据I7还有一公共点B，根据I1点A和B确定一条直线l,根据I6，直线l是f1和f2的交线，
现在我们用反证法证明l是唯一的，
即假定两平面还交于另一直线l',我们可以根据I1（唯一性）和I3_1证明存在一点C在l'上而不再l上，
根据I1（唯一性）可知A B C三点不共线，则由Incid_4_1平面f1和f2相等，与已知矛盾，故假设不成立，命题得证*)

Theorem Theorem1_2 : forall f1 f2, f1<>f2 ->
   ~ (exists A, Incid_P_F A f1 /\ Incid_P_F A f2) \/ 
  (exists! l, Incid_L_F l f1 /\ Incid_L_F l f2).
Proof.
  intros. 
  destruct (classic ((exists A, 
  Incid_P_F A f1 /\ Incid_P_F A f2))); auto.
  right. destruct H0 as [A[]].
  destruct (Incid_7 A f1 f2) as [B []]; auto.
  destruct (Incid_1 A B) as [l[]]; auto.
  exists l. split. split; eapply Incid_6; eauto; try tauto.
  intros l' Hl'.
  destruct (classic (l=l')); auto.
  destruct (n_common_point l l') as [C HC]; auto.
  assert(~ColH A B C).
  { apply unColH_t with l; tauto. }
  destruct (Incid_4_1 A B C) as [f[]]; auto.
  destruct HC,Hl'.
  assert (f= f1). { apply H9. repeat split; 
  try tauto. apply H12. auto. }
  assert (f= f2). { apply H9. repeat split; 
  try tauto. apply H13. auto. }
  subst f. tauto.
Qed.

(* 一平面和不在其上的一直线或无公共点，或有一公共点 *)

(* 证明：根据排中律，f和l要么有一公共点A，要么无公共点，无公共点时，命题显然成立，
有一公共点A时，我们通过反证法证明这公共点使唯一的，即假设还有和A不相等的公共点B，
则根据I6,直线l在平面f上相等，假设不成立，命题得证。 *)

Theorem Theorem1_3 : forall f l, ~(Incid_L_F l f )-> 
  (exists! A, Incid_P_F A f /\ Incid A l) \/ 
  ~(exists A, Incid_P_F A f /\ Incid A l).
Proof.
  intros. 
  destruct (classic (exists A, 
  Incid_P_F A f /\ Incid A l)); auto.
  left. destruct H0 as [A [H0 H1]]. exists A. 
  split; auto. intros. destruct H2.
  destruct (classic (A = x')); auto. 
  destruct H. eapply Incid_6; eauto.
Qed.


(* 定理二 *)

(* 过一直线和不在这直线上的一点，恒有一个而且只有一个平面 *)

Theorem Theorem2_1 : forall l C, ~ (Incid C l) -> 
  exists! f, Incid_P_F C f /\ Incid_L_F l f.
Proof.
  intros.
  pose proof (Incid_3_1 l) as [A[B[]]].
  assert(~ ColH A B C). {
  eapply unColH_t; eauto; tauto. }
  pose proof H2 as H2'.
  apply Incid_4_1 in H2 as [f[]].
  exists f. split. split. tauto.
  eapply Incid_6; eauto; tauto.
  intros. apply H3. destruct H4. 
  repeat split; auto; apply H5; tauto.
Qed.

(* 过有公共点的两条不同直线，恒有一个而且只有一个平面 *)

Theorem Theorem2_2 : forall l1 l2, l1<>l2 -> 
  ( exists A, Incid A l1 /\ Incid A l2 ) ->
  exists! f, Incid_L_F l1 f /\ Incid_L_F l2 f.
Proof.
  intros. destruct H0 as [A [H0 H1]].
  apply n_common_point in H as [B[]].
  assert(A<>B). { intro. subst. tauto. }
  apply Theorem2_1 in H2 as [f[]]. 
  destruct H2. apply H5 in H0.
  pose proof (Incid_6 l2 f A B H3 H1 H H0 H2).
  exists f. split; auto.
  intros. apply H4. destruct H7.
  apply H8 in H. tauto.
Qed.


(* Group 2:顺序公理 *)

Parameter BetH : Point -> Point -> Point -> Prop.

(* 直线l与线段AB有交点 *)
Definition cut (l:Line) (A B:Point) :=
  ~ Incid A l /\ ~ Incid B l /\
  exists I, Incid I l /\ BetH A I B.

Axiom BetH_1_1 : forall A B C, BetH A B C -> ColH A B C.

Axiom BetH_1_2: forall A B C, BetH A B C -> A <> C.

Axiom BetH_1_3: forall A B C, BetH A B C -> BetH C B A.

Axiom BetH_2 : forall A B, A <> B -> exists C, BetH A B C.

Axiom BetH_3 : forall A B C, BetH A B C -> ~ BetH B C A.

Axiom BetH_4: forall A B C l (H: ~ ColH A B C), 
  Incid_L_F l (proj1_sig (Cid ( Incid_4_1 A B C H ))) ->
  ~ Incid C l -> cut l A B -> cut l A C \/ cut l B C.


Corollary BetH_diff12 : forall A B C, BetH A B C -> A <> B.
Proof.
  intros. pose proof H. 
  intro. apply BetH_1_3 in H0. 
  apply BetH_3 in H0.
  subst. tauto.
Qed.

Corollary BetH_diff23 : forall A B C, BetH A B C -> B <> C.
Proof.
  intros. apply BetH_1_3 in H. 
  apply BetH_diff12 in H. auto.   
Qed.





Corollary BetH_diff_P : forall A B C, BetH A B C -> 
  A<>B /\ A<>C /\ B<>C.
Proof.
  intros. split. eapply BetH_diff12; eauto.
  split. eapply BetH_1_2; eauto.
  eapply BetH_diff23; eauto.
Qed.

Corollary BetH_3_Cor : forall A B C,  BetH A B C -> ~ BetH B A C.
Proof.
  intros. apply BetH_1_3 in H. 
  apply BetH_3 in H. auto.
Qed.

 
(* 关于cut的性质 *)

Fact exc_cut : forall A B l, cut l A B <-> cut l B A.
Proof. 
  split; intros; red;
  destruct H as [H[H1[P[]]]];
  apply BetH_1_3 in H2; repeat(split; auto);
  exists P; auto.
Qed.


Fact cut_diff : forall A B l, cut l A B -> A<>B.
Proof. 
  intros. destruct H as [?[?[I[]]]].
  apply BetH_1_2 with I; auto.
Qed.


Lemma ColH_F : forall A B C f, 
  A<>B -> ColH A B C -> Incid_P_F A f -> 
  Incid_P_F B f -> Incid_P_F C f.
Proof.
  intros. destruct H0 as [l].
  apply (Incid_6 l f A B ); auto; tauto.
Qed.

(* 证明：根据定理2中的第一个命题，直线l和点A确定唯一一个平面f,
又直线l和线段AB交于一点C，C在平面f上，根据BetH_diff12，A<>C，根据I6，直线AC在f上，
根据BetH_1_2, B在直线AC上, 所以B也在f上，即f就是所求平面。 *)

Fact cut_cof : forall A B l, cut l A B ->
  exists f, Incid_P_F A f /\ Incid_P_F B f /\ Incid_L_F l f.
Proof.
  intros. destruct H as [H[]].
  destruct H1 as [I[]].
  apply Theorem2_1 in H as [f[]].
  destruct H. exists f. repeat (split; auto).
  apply H4 in H1. apply (ColH_F A I B); auto.
  eapply BetH_diff12; eauto.
  apply BetH_1_1. auto.
Qed.

(* 定理3 : 对于两点A和C，直线AC上恒至少有一点B，在A和C之间 *)

Corollary outline : forall l, exists A,  ~ Incid A l.
Proof.
  intros. pose proof (Incid_3_2) as [A[ B [C H2]]].
  destruct (classic (Incid A l)).
  - destruct (classic (Incid B l)).
    + assert(~ Incid C l). { intro.
      apply H2. exists l; auto. }
      exists C; auto. 
    + exists B; auto.
  - exists A; auto. 
Qed.


Lemma exists_unColH : forall A B, A<>B -> 
  exists C, ~ ColH A B C.
Proof.
  intros. pose proof H.
  apply Incid_1 in H as [l[]].
  pose proof (outline l) as [C].
  exists C. 
  eapply unColH_t; eauto; tauto. 
Qed. 

Lemma ColH_n_ColH : forall A B C D, A<>D -> B<>D 
  -> ~ ColH A B C -> ColH A B D 
  -> ~ ColH A D C /\ ~ ColH B D C.
Proof.
  intros. split; intro; destruct H2,H3.
  - apply (line_eq A D x x0) in H; try tauto.
    subst. apply H1. exists x0; tauto.
  - apply (line_eq B D x x0) in H0; try tauto.
    subst. apply H1. exists x0; tauto.
Qed.


Lemma ColH_com : forall A B C D,
  A<>B -> ColH A B C -> ColH A B D -> ColH A C D.
Proof.
  intros. destruct H0,H1.
  apply (line_eq A B x x0) in H; try tauto.
  subst. exists x0. tauto.
Qed. 



Theorem Theorem3 : forall A C, A <> C 
  -> exists B, BetH A B C.
Proof.
  intros. pose proof H.
  apply exists_unColH in H as [E].
  assert (A<>E). 
  { apply not_ColH in H. tauto. }
  apply BetH_2 in H1 as [F].
  pose proof H1 as H1'. apply BetH_1_1 in H1'.
  assert (F<>C).
  { intro. subst. apply H. ColH_P. }
  pose proof H2 as HFC.
  apply BetH_2 in H2 as [G].
  pose proof H2 as H2'. apply BetH_1_1 in H2'.
  assert (A<>F). { apply BetH_1_2 in H1. auto. }
  assert (~ ColH A F C). { intro.
  destruct H1' as [l].
  destruct H4 as [l0].
  apply (line_eq A F l l0) in H3; try tauto.
  subst. apply H. exists l0. tauto. }
  pose proof H4 as H4'.
  pose proof (proj2_sig (Cid (Incid_4_1 A F C H4))) as [].
  set (proj1_sig (Cid (Incid_4_1 A F C H4))) as f.
  assert(Incid_P_F E f). 
  { apply (ColH_F A F E); auto; try tauto. ColH_P. }
  assert (Incid_P_F G f). 
  { apply (ColH_F F C G); auto; tauto. }
  assert (E<>F). { apply BetH_diff23 in H1. auto. }
  assert (E<>G). { intro.
  subst G. destruct H2' as [l].
  destruct H1' as [l0].  
  apply (line_eq E F l l0) in H9; try tauto. 
  subst. apply H. exists l0; tauto. }
  pose proof H10 as H10'.
  apply Incid_1 in H10 as [l[]].
  assert(~ ColH C G A /\ ~ ColH F G A).
  { apply ColH_n_ColH. apply BetH_diff23 in H2; auto.
  apply BetH_1_2 in H2; auto. n_ColH_P. ColH_P. }  
  assert (~Incid A l). { intro. destruct H12.
  apply H14. exists l. destruct H1' as [l0].
  apply BetH_diff12 in H1.
  apply (line_eq A E l l0) in H1; auto; try tauto.
  subst. tauto. }
  assert(F<>G). { apply BetH_1_2 in H2; auto. }
  assert (~Incid F l). { intro. assert (ColH F E C).
  apply (ColH_com F G E C); auto. exists l; tauto.
  ColH_P. apply H4'. assert (F<>E).
  apply BetH_diff23 in H1. auto. 
  apply (ColH_com F E A C) in H17; auto. ColH_P.
  ColH_P. }
  assert (~Incid C l). { intro. 
  assert (ColH G F E).
  apply (ColH_com G C F E); auto; try ColH_P.
  apply BetH_diff23 in H2; auto.
  exists l; tauto. apply H4'. 
  apply (ColH_com F G E C) in H14; auto; try ColH_P.
  assert(F<>E). auto.
  apply (ColH_com F E C A) in H18; auto; ColH_P. }
  assert(cut l A F). {
  repeat split; auto. exists E; tauto. }
  assert (cut l A C \/ cut l F C). {
  apply BetH_4 with H4; auto.
  apply Incid_6 with E G; try tauto. }
  destruct H18; destruct H18 as [H18'[H18''[D]]].
  - exists D. tauto.
  - destruct H18. pose proof H19. 
    apply BetH_1_1 in H19.
    pose proof H20 as H20'. apply BetH_1_2 in H20.
    apply (ColH_com F C D G) in H20; auto; try ColH_P.
    assert (G<>D). { apply BetH_3 in H2.
    apply BetH_1_3 in H20'. IST. }
    apply (ColH_com G D F E) in H21; try ColH_P.
    apply (unColH_t E G) in H18'; try tauto.
    destruct H18'. ColH_P.
    exists l. tauto. 
Qed.

(* 定理4： 一直线上的任意三点A,B,C中，必有一点在其他两点之间 *)

Theorem Theorem4_1 : forall A B C, A<>B -> B<>C -> C<>A 
  -> ColH A B C -> 
  ( BetH A C B \/ BetH B A C \/ BetH A B C ).
Proof. 
  intros A B C HAB HBC HCA H.
  destruct H as [l [HA [HB HC]]].
  destruct (classic (BetH A C B)); auto.
  destruct (classic (BetH B A C)); auto. 
  pose proof (outline l) as [D H2].
  assert (A<>D). { IST. }
  pose proof H1. apply Incid_1 in H3 as [l0[]].
  assert (B<>D). { IST. }
  apply BetH_2 in H5 as [G].
  pose proof H5.
  apply BetH_diff_P in H6 as [H6A[H6B H6C]].
  pose proof H5. apply BetH_1_1 in H6 as [l1].
  assert(~Incid G l). { intro.
  apply (line_eq B G l l1) in H6B; try tauto.
  subst. tauto. }
  assert(~ColH B C G). { eapply unColH_t; eauto. }
  assert (~ Incid B l0).
  { intro. apply (line_eq A B l0 l) in HAB; try tauto.
    subst. tauto. }
  assert (~ Incid G l0). 
  { intro. apply (line_eq D G l0 l1) in H6C; try tauto.
    subst. tauto. } 
  assert (~ Incid C l0). 
  { intro. apply (line_eq C A l0 l) in HCA; try tauto.
    subst. tauto. } 
  assert (cut l0 B G). { repeat split; auto. 
  exists D. tauto. }
  assert(~ColH B G C). { n_ColH_P. }
  pose proof (Theorem2_1 l D H2) as [f[[HfA HfB] HfC]].
  assert(Incid_L_F l1 f) as Hl1.
  { apply (Incid_6 l1 f B D); try tauto.
    apply HfB; tauto. }
  assert(Incid_L_F l0 f) as Hl0.
  { apply (Incid_6 l0 f A D); try tauto.
    apply HfB; tauto. }
  assert(Incid_P_F G f) as HG. { apply Hl1; tauto. }
  assert(cut l0 B C \/ cut l0 G C) as []. {
  apply BetH_4 with H13; auto.
  pose proof (proj2_sig (Cid (Incid_4_1 B G C H13))) as [].
  set (proj1_sig (Cid (Incid_4_1 B G C H13))) as f1.
  assert(f1=f). { apply H15. 
  repeat split; auto; apply HfB; auto. }
  subst. auto. }
  - destruct H14 as [H14A [H14B [E []]]].
    assert(A<>E). { IST. }
    apply BetH_1_1 in H15 as [l'].
    apply (line_eq B C l' l) in HBC; try tauto.
    subst. apply (line_eq A E l l0) in H16; try tauto.
    subst. tauto. 
  - assert(~ColH A B G). { eapply unColH_t; eauto. }
    assert(C<>D). { IST. } 
    pose proof H16 as HCD.
    apply Incid_1 in H16 as [l2[]].
    assert (~ Incid A l2).
    { intro. apply (line_eq C A l2 l) in HCA; try tauto.
      subst. tauto. }
    assert (~ Incid B l2). 
    { intro. apply (line_eq B C l2 l) in HBC; try tauto.
      subst. tauto. } 
    assert (~ Incid G l2). 
    { intro. apply (line_eq D G l2 l1) in H6C; try tauto.
    subst. tauto. } 
    assert (cut l2 B G). { repeat split; auto. 
    exists D. tauto. }
    assert(~ColH B G A). { n_ColH_P. }
    assert(Incid_L_F l2 f) as Hl2.
    { apply (Incid_6 l2 f C D); try tauto.
      apply HfB. tauto. }
    assert(cut l2 B A \/ cut l2 G A) as []. {
    apply BetH_4 with H22; auto.
    pose proof (proj2_sig (Cid (Incid_4_1 B G A H22))) as [].
    set (proj1_sig (Cid (Incid_4_1 B G A H22))) as f1.
    assert(f1=f). { apply H24. 
    repeat split; auto; apply HfB; tauto. }
    subst. auto. }
    + destruct H23 as [H23A [H23B [F[]]]].
      assert(F<>C). { intro. subst. 
      apply BetH_1_3 in H24; tauto. }
      apply BetH_1_1 in H24 as [l'].
      apply (line_eq A B l' l) in HAB; try tauto.
      subst. apply (line_eq F C l l2) in H25; try tauto.
      subst. tauto.
    + destruct H23 as [H23A [H23B [F[]]]].
      destruct H14 as [H14A [H14B [E []]]].
      pose proof H25 as H25'.
      apply BetH_1_1 in H25 as [l'].
      assert(E<>A). { intro. subst.
      apply (line_eq C A l' l) in HCA; try tauto.
      subst. tauto. }
      assert(E<>D). { intro. subst.
      apply (line_eq D G l' l1 ) in H6C; try tauto.
      subst. apply (line_eq B C l1 l) in HBC; try tauto.
      subst. tauto. }
      assert (~ColH G A E). { 
      intro. destruct H28 as [l''].
      apply (line_eq E A l'' l0) in H26; try tauto.
      subst. tauto. } 
      assert (~ Incid E l2). 
      { intro. apply (line_eq E D l2 l0) in H27; try tauto.
        subst. tauto. }
      assert (cut l2 G A). { repeat split; auto. 
      exists F. tauto. }
      assert(cut l2 G E \/ cut l2 A E) as []. {
      apply BetH_4 with H28; auto.
      pose proof (proj2_sig (Cid (Incid_4_1  G A E H28))) as [].
      set (proj1_sig (Cid (Incid_4_1 G A E H28))) as f1.
      assert(f1=f). { apply H32. 
      repeat split; auto; apply HfB; tauto. }
      subst. auto. }
      * destruct H31 as [H31A [H31B [D'[]]]].
        pose proof H25'.
        apply BetH_diff12 in H25'.
        pose proof H32 as H32'.
        apply BetH_1_1 in H32 as [l''].
        apply (line_eq G E l'' l') in H25'; try tauto.
        subst. assert(D'<>C). { intro.
        subst. apply BetH_3 in H33.
        apply BetH_1_3 in H32'. tauto. }  
        apply (line_eq D' C l' l2) in H34; try tauto.
        subst; tauto. 
      * destruct H31 as [H31A [H31B [D'[]]]].
        destruct (classic (D' = D)).
        -- subst. assert (~ColH A E C). { 
           intro. destruct H33 as [l''].
           apply (line_eq C A l'' l) in HCA; try tauto.
           subst. apply (line_eq E A l0 l) in H26; try tauto.
           subst. tauto. }
           assert (~ Incid A l1).
           { intro. apply (line_eq A B l1 l) in HAB; try tauto.
             subst. tauto. }
           assert (~ Incid E l1). 
           { intro. apply (line_eq E D l1 l0) in H27; try tauto.
             subst. tauto. } 
           assert (~ Incid C l1). 
           { intro. apply (line_eq B C l1 l) in HBC; try tauto.
             subst. tauto. } 
           assert (cut l1 A E). { repeat split; auto. 
           exists D. tauto. }
           assert(cut l1 A C \/ cut l1 E C) as []. {
           apply BetH_4 with H33; auto.
           pose proof (proj2_sig (Cid (Incid_4_1 A E C H33))) as [].
           set (proj1_sig (Cid (Incid_4_1 A E C H33))) as f1.
           assert(f1=f). { apply H39. 
           repeat split; auto; apply HfB; tauto. }
           subst. auto. }
           { destruct H38 as [H38A [H38B [B'[]]]].
             destruct (classic (B'=B)). subst. auto.
             apply BetH_1_1 in H39 as [l''].
             apply (line_eq C A l'' l) in HCA; try tauto.
             subst. apply (line_eq B' B l1 l) in H40; try tauto.
             subst. tauto. }
           { destruct H38 as [H38A [H38B [B'[]]]].
             pose proof H39.
             apply BetH_1_1 in H39 as [l''].
             pose proof H25'.
             apply BetH_diff23 in H25'.
             apply (line_eq E C l'' l') in H25'; try tauto.
             subst. assert (B'<>G). { intro. subst.
             apply BetH_1_3 in H40. apply BetH_3 in H40.
             tauto. } apply (line_eq B' G l' l1) in H42; try tauto.
             subst. tauto. }
        -- apply BetH_1_1 in H32 as [l''].
           apply (line_eq E A l'' l0) in H26; try tauto.
           subst. 
           apply (line_eq D' D l0 l2) in H33; try tauto.
           subst. tauto.
Qed. 

(* 定理四：一直线上的任意三点A,B,C中，只有一点在其他两点之间 *) 
     
Theorem Theorem4_2 : forall A B C,  BetH A B C ->  
  ~ BetH B C A /\ ~ BetH B A C.
Proof.
  intros. split.
  - apply BetH_3; auto.
  - apply BetH_3_Cor; auto. 
Qed.

(* 定理5 ：一直线上的任意四点，恒能如是记之为A,B,C,D,使得记为B的这一点既在A和C之间，又在A和D之间；
          而且记为C的这一点既在A和D之间，又在B和D之间 *)

Lemma lem1_1_T5 : forall A B C D ,
  BetH A B C -> BetH B C D -> BetH A C D. 
Proof.
  intros. pose proof H. pose proof H0.
  apply BetH_diff_P in H1 as [H1[]]. 
  apply BetH_diff_P in H2 as [H2[]].
  pose proof H as H'.
  pose proof H0 as H0'. 
  apply BetH_1_1 in H'. apply BetH_1_1 in H0'.
  destruct H' as [l].
  destruct H0' as [l0].
  apply (line_eq B C l l0) in H4; try tauto.
  subst l0. pose proof (outline l) as [E HL].
  assert (C<>E). { IST. } 
  pose proof H4. apply BetH_2 in H9 as [F]. 
  pose proof H9. apply BetH_1_2 in H10. 
  pose proof H9. apply BetH_1_1 in H11 as [l0].
  assert (~ ColH C F B). { intro.
  destruct H12 as [l']. 
  apply (line_eq B C l' l) in H2; try tauto. subst.
  apply (line_eq C F l l0) in H10; try tauto.
  subst. tauto. }
  assert(A<>E). { IST. }
  assert(E<>F). { apply BetH_diff23 in H9. auto. }
  pose proof H13 as H13'.
  apply Incid_1 in H13 as [l1[]]. 
  assert (~Incid F l1). { intro.
  apply (line_eq E F l1 l0) in H14; try tauto. 
  subst. apply (line_eq A C l l0) in H3; try tauto. 
  subst. tauto. } 
  assert (~Incid C l1). { intro.
  apply (line_eq A C l1 l) in H3; try tauto. 
  subst. tauto. } 
  assert (~Incid B l1). { intro.
  apply ( line_eq A B l1 l) in H1; try tauto. 
  subst. tauto. }
  assert (cut l1 C F).
  { repeat split; auto. exists E. tauto. }
  pose proof (Theorem2_1 l E HL) as [f[[HA HB] HC]].
  assert(Incid_L_F l1 f) as Hl1.
  { apply (Incid_6 l1 f A E); try tauto.
    apply HB; tauto. }
  assert(Incid_L_F l0 f) as Hl0.
  { apply (Incid_6 l0 f C E); try tauto.
    apply HB; tauto. }
  assert(cut l1 C B \/ cut l1 F B) as [].
  { apply BetH_4 with H12; auto.
    pose proof (proj2_sig (Cid (Incid_4_1 C F B H12))) as [].
    set (proj1_sig (Cid (Incid_4_1 C F B H12))) as f1.
    assert(f1=f). { apply H21.
    repeat split; try (apply HB; tauto).
    apply Hl0. tauto.  } subst. auto. }
  - destruct H20 as [H20A[H20B[G[]]]].
    pose proof H21.
    apply BetH_1_1 in H21 as [l'].
    apply (line_eq B C l' l) in H2; try tauto.
    subst. assert(A<>G). { intro. subst.
    apply Theorem4_2 in H22. tauto. }
    apply (line_eq A G l l1) in H2; try tauto.
    subst. tauto.
  - destruct H20 as [H20A[H20B[G[]]]].
    pose proof H21. apply BetH_diff_P in H21 as [H21[]].
    pose proof H22 as H22'.
    apply BetH_1_1 in H22 as [l'].
    assert(~ Incid G l). { intro.
    apply (line_eq G B l l') in H24; try tauto.
    subst l'. apply (line_eq C F l l0) in H10; try tauto.
    subst. tauto. }
    assert(~ColH B D G). { eapply unColH_t; eauto; tauto. }
    assert(~Incid G l0). { intro. 
    apply (line_eq F G l0 l') in H21; try tauto. subst.
    apply (line_eq B C l l') in H2; try tauto. subst.
    tauto. }
    assert (~Incid B l0). { intro.
    apply (line_eq F B l0 l') in H23; try tauto. 
    subst. tauto. }
    assert (~Incid D l0). { intro.
    apply ( line_eq C D l0 l) in H6; try tauto. 
    subst. tauto. }
    assert(cut l0 B D). { repeat (split; auto).
    exists C; tauto. }
    assert(cut l0 B G \/ cut l0 D G) as [].
    { apply BetH_4 with H26; auto.
      pose proof (proj2_sig (Cid (Incid_4_1 B D G H26))) as [].
      set (proj1_sig (Cid (Incid_4_1 B D G H26))) as f1.
      assert(f1=f). { apply H32.
      repeat split; try (apply HB; tauto).
      apply Hl1; tauto. } subst. auto. }
    + destruct H31 as [H31A[H31B[P[]]]].
      pose proof H32. apply BetH_1_1 in H33 as [l''].
      apply (line_eq G B l'' l') in H24; try tauto.
      subst. assert(P<>F). { intro. subst.
      apply BetH_3 in H32. tauto. }
      apply (line_eq P F l' l0) in H24; try tauto.
      subst. tauto.
    + destruct H31 as [H31A[H31B[P[]]]].
      assert (A<>D). { intro. subst.
      apply BetH_3 in H. tauto. }
      assert(~ColH A D G). 
      { apply unColH_t with (l:=l); tauto. }
      assert (~Incid A l0). { intro.
      apply (line_eq A C l0 l) in H3; try tauto. 
      subst. tauto. }
      assert(cut l0 D G). { repeat (split; auto).
      exists P; tauto. }
      assert(~ColH D G A). { n_ColH_P. }
      assert(cut l0 D A \/ cut l0 G A) as [].
      { apply BetH_4 with H37; auto. 
        pose proof (proj2_sig (Cid (Incid_4_1 D G A H37))) as [].
        set (proj1_sig (Cid (Incid_4_1 D G A H37))) as f1.
        assert(f1=f). { apply H39.
        repeat split; try (apply HB; tauto).
        apply Hl1; tauto. } subst. auto. }
      * destruct H38 as [H38A[H38B[C'[]]]].
        destruct (classic (C=C')). 
        subst. apply BetH_1_3. auto.
        apply BetH_1_1 in H39 as [l''].
        apply (line_eq A D l l'') in H33; try tauto.
        subst l''. apply (line_eq C C' l l0) in H40; try tauto.
        subst. tauto. 
      * destruct H38 as [H38A[H38B[C'[]]]].
        pose proof H39. assert(A<>G). {
        IST. }
        assert(~ColH A C E). { eapply unColH_t; eauto; tauto. }
        assert(~Incid A l'). { intro. 
        apply (line_eq A B l' l) in H1; try tauto.
        subst. tauto. }
        assert(~Incid C l'). { intro. 
        apply (line_eq B C l' l) in H2; try tauto.
        subst. tauto. }
        assert(~Incid E l'). { intro.
        apply (line_eq E F l' l0) in H14; try tauto.
        subst. tauto. }
        assert(cut l' A C). { repeat (split; auto).
        exists B; tauto. }
        assert(cut l' A E \/ cut l' C E) as [].
        { apply BetH_4 with H42; auto. 
          pose proof (proj2_sig (Cid (Incid_4_1 A C E H42))) as [].
          set (proj1_sig (Cid (Incid_4_1 A C E H42))) as f1.
          assert(f1=f). { apply H48.
          repeat split; try (apply HB; tauto); auto. }
          subst. apply (Incid_6 l' f1 F B); try tauto.
          apply Hl0; tauto. apply HB; tauto. } 
        destruct H47 as [H47A[H47B[G'[]]]].
        -- destruct (classic (G'=G)). subst.
           apply BetH_1_1 in H40 as [l''].
           apply (line_eq A G l'' l1) in H41; try tauto.
           subst. assert(C'<>E). { intro. subst.
           apply Theorem4_2 in H48. tauto. }
           apply (line_eq C' E l0 l1) in H41; try tauto.
           subst. tauto. 
           apply BetH_1_1 in H48 as [l''].
           apply (line_eq A E l'' l1) in H13'; try tauto.
           subst. apply (line_eq G' G l' l1) in H49; try tauto.
           subst. tauto.
        -- destruct H47 as [H47A[H47B[G'[]]]].
           assert(G'<>F). { intro. subst.
           apply Theorem4_2 in H9. 
           apply BetH_1_3 in H48. tauto. }
           apply BetH_1_1 in H48 as [l''].
           apply (line_eq C E l'' l0) in H4; try tauto.
           subst. apply (line_eq G' F l' l0) in H49; subst; tauto.
Qed.


Lemma lem1_2_T5 : forall A B C D, BetH A B C -> 
  BetH B C D -> BetH A B D.
Proof. 
  intros. apply BetH_1_3. 
  apply BetH_1_3 in H.
  eapply lem1_1_T5; eauto. 
  apply BetH_1_3; auto.
Qed.

Lemma lem1_T5 : forall A B C D, BetH A B C -> 
  BetH B C D -> BetH A C D /\ BetH A B D.
Proof.
  intros. split. eapply lem1_1_T5; eauto.
  eapply lem1_2_T5; eauto.
Qed.
 
Lemma lem2_1_T5 : forall A B C D, BetH A B C -> 
  BetH A C D -> BetH B C D.
Proof.
  intros. pose proof H. pose proof H0.
  apply BetH_diff_P in H1 as [H1[]]. 
  apply BetH_diff_P in H2 as [H2[]].
  pose proof H as H'.
  pose proof H0 as H0'. 
  apply BetH_1_1 in H' as [l].
  apply BetH_1_1 in H0' as [l0].
  apply (line_eq A C l l0) in H2; try tauto.
  subst l0. pose proof (outline l) as [G HL].
  assert(B<>G). { IST. }
  pose proof H2. apply BetH_2 in H9 as [F].
  pose proof H9. apply BetH_1_1 in H10 as [l0].
  pose proof H9. apply BetH_diff_P in H11 as [H11A[H11B]].
  assert(~Incid F l). { intro.
  apply (line_eq B F l l0) in H11B; try tauto.
  subst. tauto. }
  assert(C<>F). { IST. }
  pose proof H13. apply Incid_1 in H14 as [l1[]].
  assert(~ColH A D G). { eapply unColH_t; eauto; tauto. }
  assert (~Incid A l1). { intro.
  apply (line_eq A C l1 l) in H3; try tauto. 
  subst. tauto. } 
  assert (~Incid D l1). { intro.
  apply ( line_eq C D l1 l) in H6; try tauto. 
  subst. tauto. }
  assert(~Incid G l1). { intro.
  apply (line_eq G F l1 l0) in H11; try tauto.
  subst. apply ( line_eq B C l0 l) in H4; try tauto. 
  subst. tauto. } 
  assert (cut l1 A D).
  { repeat split; auto. exists C. tauto. }
  pose proof (Theorem2_1 l G HL) as [f[[HA HB] HC]].
  assert(Incid_P_F A f /\ Incid_P_F B f /\ 
  Incid_P_F C f /\ Incid_P_F D f) as HD.
  { repeat split; apply HB; tauto. }
  assert(Incid_L_F l0 f) as Hl0.
  { apply (Incid_6 l0 f B G); tauto. }
  assert(Incid_P_F F f) as HF.
  { apply Hl0; tauto. }
  assert(Incid_L_F l1 f) as Hl1.
  { apply (Incid_6 l1 f C F); tauto. }
  assert(cut l1 A G \/ cut l1 D G) as [].
  { apply BetH_4 with H16; auto. 
    pose proof (proj2_sig (Cid (Incid_4_1 A D G H16))) as [].
    set (proj1_sig (Cid (Incid_4_1 A D G H16))) as f1.
    assert(f1=f). { apply H22. tauto. }
    subst. auto. }
  - assert(A<>G). { IST. }
    pose proof H22. apply Incid_1 in H23 as [l2[]].
    assert(Incid_L_F l2 f) as Hl2. {
    apply (Incid_6 l2 f A G); tauto. }
    assert(~ColH B C F). { eapply unColH_t; eauto; tauto. }
    assert (~Incid B l2). { intro.
    apply (line_eq A B l2 l) in H1; try tauto. 
    subst. tauto. } 
    assert (~Incid C l2). { intro.
    apply ( line_eq A C l2 l) in H3; try tauto. 
    subst. tauto. }
    assert(~Incid F l2). { intro.
    apply (line_eq G F l2 l0) in H11; try tauto.
    subst. tauto. }
    assert (cut l2 B F).
    { repeat split; auto. exists G. tauto. }
    assert(~ColH B F C). { n_ColH_P. }
    assert(cut l2 B C \/ cut l2 F C) as [].
    { apply BetH_4 with H30; auto. 
      pose proof (proj2_sig (Cid (Incid_4_1 B F C H30))) as [].
      set (proj1_sig (Cid (Incid_4_1 B F C H30))) as f1.
      assert(f1=f). { apply H32. tauto. }
      subst. auto. } 
    + destruct H31 as [H31A[H31B[A'[]]]].
      destruct (classic(A'=A)).
      subst. apply Theorem4_2 in H32; tauto.
      apply (line_eq A' A l2 l) in H33; try tauto.
      subst. tauto. apply BetH_1_1 in H32 as [l'].
      apply (line_eq B C l' l) in H4; try tauto.
      subst. tauto.
    + destruct H31 as [H31A[H31B[A'[]]]].
      pose proof H32. apply BetH_1_1 in H33 as [l'].
      pose proof H32. apply BetH_diff_P in H34 as [H34A[H34B]].
      apply (line_eq C F l' l1) in H13; try tauto.
      subst.
      assert(~ColH A C A').
      { intro. destruct H13 as[l'].
      apply (line_eq A C l' l) in H3; try tauto.
      subst. apply (line_eq A' C l1 l) in H34; try tauto. 
      subst. tauto. }
      assert (~Incid A l0). { intro.
      apply (line_eq A B l0 l) in H1; try tauto. 
      subst. tauto. }
      assert(~Incid C l0). { intro.
      apply (line_eq B C l0 l) in H4; try tauto.
      subst. tauto. }
      assert (~Incid A' l0). { intro.
      apply (line_eq F A' l0 l1) in H34A; try tauto.
      subst. tauto. }
      assert (cut l0 A C).
      { repeat split; auto. exists B. tauto. }
      assert(cut l0 A A' \/ cut l0 C A') as [].
      { apply BetH_4 with H13; auto. 
        pose proof (proj2_sig (Cid (Incid_4_1 A C A' H13))) as [].
        set (proj1_sig (Cid (Incid_4_1 A C A' H13))) as f1.
        assert(f1=f). { apply H40; repeat split; try tauto.
        apply Hl2; auto. } subst. auto. }
      * destruct H39 as [H39A[H39B[G'[]]]].
        destruct (classic(G'=G)).
        subst. destruct H21 as [H21A[H21B[P[]]]].
        assert(A'<>P). { intro. subst.
        apply Theorem4_2 in H41. apply BetH_1_3 in H40. tauto. }
        apply (line_eq A' P l1 l2) in H42; try tauto.
        subst. tauto. apply BetH_1_1 in H41 as [l'].
        apply (line_eq A G l' l2) in H22; try tauto.
        subst. tauto.
        apply BetH_1_1 in H40 as [l'].
        assert(A<>A'). { IST. }
        apply (line_eq A A' l' l2) in H42; try tauto.
        subst. apply (line_eq G' G l0 l2) in H41; try tauto.
        subst. tauto.
      * destruct H39 as [H39A[H39B[G'[]]]].
        pose proof H40. apply BetH_1_1 in H41 as [l'].
        apply (line_eq A' C l' l1) in H34; try tauto.
        subst. assert(F<>G').
        { intro. subst. apply BetH_3 in H40. tauto. }
        apply (line_eq F G' l1 l0) in H34; try tauto.
        subst. tauto.
  - destruct H21 as [H21A[H21B[P[]]]].
    assert(B<>D). { intro. subst.
    apply BetH_3 in H0. apply BetH_1_3 in H; tauto. }
    assert(~ColH B D G). { apply unColH_t with (l:=l); tauto. } 
    assert (~Incid B l1). { intro.
    apply (line_eq B F l1 l0) in H11B; try tauto. 
    subst;  tauto. }
    assert (cut l1 D G).
    { repeat split; auto. exists P. tauto. }
    assert(~ColH D G B). { n_ColH_P. }
    assert(cut l1 D B \/ cut l1 G B) as [].
    { apply BetH_4 with H27; auto. 
      pose proof (proj2_sig (Cid (Incid_4_1 D G B H27))) as [].
      set (proj1_sig (Cid (Incid_4_1 D G B H27))) as f1.
      assert(f1=f). { apply H29; tauto. } subst. auto. }
    + destruct H28 as [H28A[H28B[C'[]]]].
      destruct (classic (C'=C)).
      subst. apply BetH_1_3. auto.
      apply (line_eq C' C l1 l) in H30; try tauto.
      subst. tauto. apply BetH_1_1 in H29 as [l'].
      apply (line_eq B D l' l) in H23; try tauto.
      subst. tauto.
    + destruct H28 as [H28A[H28B[C'[]]]].
      assert(C'<>F). { intro. subst.
      apply Theorem4_2 in H9. tauto. }
      apply BetH_1_1 in H29 as [l'].
      apply (line_eq B G l' l0) in H11A; try tauto.
      subst. apply (line_eq C' F l0 l1) in H30; try tauto.
      subst. tauto.
Qed.

Lemma lem2_T5 : forall A B C D,  BetH A B C -> BetH A C D 
  ->  BetH B C D /\ BetH A B D.
Proof.
  intros. pose proof (lem2_1_T5 A B C D H H0).
  split; auto.
  apply (lem1_T5 A B C D); auto.  
Qed.
  
Lemma lem3_T5 : forall A B C D l, 
  A<>B -> B<>C -> C<>D -> A<>D -> A<>C -> B<>D ->
  Incid A l -> Incid B l -> Incid C l -> Incid D l -> 
  (BetH A B C /\ BetH A D C)\/ (BetH A C B /\ BetH A D B) \/
  (BetH B A C /\ BetH B D C) \/ (BetH B A D /\ BetH B C D) \/ 
  (BetH C A D /\ BetH C B D) \/ (BetH A B D /\ BetH A C D).
Proof.
  intros. destruct (classic (BetH A B C /\ BetH A D C)); auto.
  apply not_and_or in H9 as [].
  - assert(ColH A B C). { exists l; auto. }
    apply Theorem4_1 in H10; auto.
    destruct H10 as [H10|[H10|H10]]; try tauto.
    + destruct (classic (BetH A D B)); auto.
      assert(ColH A D B). { exists l; auto. }
      apply Theorem4_1 in H12; auto.
      destruct H12 as [H12|[H12|H12]]; try tauto.
      * pose proof (lem2_T5 A C B D H10 H12). tauto.
      * apply BetH_1_3 in H10. apply BetH_1_3 in H12.
        pose proof (lem2_T5 B C A D H10 H12). tauto. 
    + destruct (classic (BetH B D C)); auto.
      assert(ColH B D C). { exists l; auto. }
      apply Theorem4_1 in H12; auto.
      destruct H12 as [H12|[H12|H12]]; try tauto.
      * pose proof (lem2_T5 B A C D H10 H12). tauto.
      * apply BetH_1_3 in H10. apply BetH_1_3 in H12.
        pose proof (lem2_T5 C A B D H10 H12). tauto.
  - assert(ColH A D C). { exists l; auto. }
    apply Theorem4_1 in H10; auto.
    destruct H10 as [H10|[H10|H10]]; try tauto.
    + destruct (classic (BetH A B D)). auto 7.
      assert(ColH A B D). { exists l; auto. }
      apply Theorem4_1 in H12; auto.
      destruct H12 as [H12|[H12|H12]]; try tauto.
      * pose proof (lem2_T5 A C D B H10 H12). tauto.
      * apply BetH_1_3 in H10. apply BetH_1_3 in H12.
        pose proof (lem2_T5 D C A B H10 H12) as [].
        apply BetH_1_3 in H14. 
        apply BetH_1_3 in H12. tauto. 
    + apply BetH_1_3 in H10. 
      destruct (classic (BetH C B D)); auto 7.
      assert(ColH C B D). { exists l; auto. }
      apply Theorem4_1 in H12; auto.
      destruct H12 as [H12|[H12|H12]]; try tauto.
      * pose proof (lem2_T5 C A D B H10 H12) as [].
        apply BetH_1_3 in H12. apply BetH_1_3 in H14. auto.
      * apply BetH_1_3 in H10. apply BetH_1_3 in H12.
        pose proof (lem2_T5 D A C B H10 H12) as []. 
        apply BetH_1_3 in H14. apply BetH_1_3 in H12. auto 6.
Qed.
 

Theorem Theorem5 : forall A B C D, B<>C ->
  BetH A B D -> BetH A C D -> 
  ( BetH A B C /\ BetH B C D) \/
  ( BetH A C B /\ BetH C B D). 
Proof.
  intros. pose proof H0 as H0'. 
  apply BetH_diff_P in H0' as [HA [HB HC]].
  destruct (classic (BetH A B C)). 
  - pose proof (lem2_T5 A B C D H2 H1). tauto.
  - assert(ColH A B C). { apply BetH_1_1 in H0 as []. 
    apply BetH_1_1 in H1 as [].
    apply (line_eq A D x x0) in HB; try tauto.
    subst. exists x0. tauto. } 
    apply Theorem4_1 in H3; auto.
    destruct H3 as [H3|[H3|H3]]; try tauto.
    + pose proof (lem2_T5 A C B D H3 H0). tauto.
    + apply BetH_1_3 in H3.
      pose proof (lem1_T5 C A B D H3 H0) as [].
      apply Theorem4_2 in H5. tauto.
    + apply BetH_diff12 in H1. auto.     
Qed.




(* 定义：A和B在平面f上直线l的异侧  *)

Definition Heteromeral_L A B l := cut l A B.


(* 定义：A和A'在平面f上直线l的同侧  *)

Definition Ipsilateral_L' A A' l f := 
  Incid_P_F A f /\ Incid_P_F A' f /\ Incid_L_F l f
  /\ ~ Incid A l /\ ~ Incid A' l /\ ~ cut l A A'. 


Definition Ipsilateral_L A A' l := 
  exists P, cut l A P /\ cut l A' P.

(* 下面证明Ipsilateral_L'与Ipsilateral_L等价 *)

(* 证明：根据I3，可在直线l上取一点B，根据II2，在直线AB上可取一点P，使得BetH A B P,
   P就是所求点。 *)
Lemma cut_exists : forall A l, ~ Incid A l ->
  exists P, cut l A P.
Proof.
  intros. destruct (Incid_3_1 l) as [B [C [H0[]]]].
  assert(A<>B). { IST. }
  apply BetH_2 in H3 as [].
  exists x. split; auto. split.
  - intro. pose proof H3.
    apply BetH_diff_P in H5 as [H5A[H5B]]. 
    apply BetH_1_1 in H3. destruct H3 as [l1].
    apply (line_eq B x l l1) in H5; auto; 
    subst; tauto. 
  - exists B. tauto.
Qed.

Lemma ColH_cut : forall A B C l, ColH A B C -> 
  ~ Incid C l -> cut l A B -> 
  cut l C B \/ cut l A C.
Proof.
  intros. destruct H1 as [H1 [H1' [I [H1'' H2]]]].
  destruct H. assert (cut l A B).
  { repeat(split; auto). exists I; auto. } 
  destruct (classic (A=C)).
  - subst. auto. 
  - destruct (classic (B=C)). 
    + subst; auto.
    + pose proof H2. apply BetH_1_1 in H2 as [].
      pose proof H6. apply BetH_diff_P in H6. 
      destruct H6 as [H6'[]].
      destruct (classic (BetH A B C)). 
      pose proof (lem2_T5 A I B C H7 H9).
      right. repeat(split; auto). 
      * exists I; tauto.
      * destruct (classic (BetH A C B)). 
        assert(I<>C). { IST. }
        pose proof (Theorem5 A I C B H11 H7 H10).
        destruct H12. right. 
        repeat(split; auto). exists I; tauto.
        left. repeat(split; auto).
        exists I; tauto.
        assert (BetH A C B \/ BetH B A C \/ BetH A B C).
        { apply Theorem4_1; auto. exists x; auto. } 
        repeat destruct H11; try tauto. 
        apply BetH_1_3 in H7. 
        pose proof (lem2_T5 B I A C H7 H11) as []. 
        apply BetH_1_3 in H13. left. 
        repeat(split; auto). exists I; auto.
Qed.


Lemma Ip_L: forall A A' l f,
  Ipsilateral_L' A A' l f -> Ipsilateral_L A A' l.
Proof.
  intros. destruct H as [H[H0[H1[H2 []]]]].
  destruct (cut_exists A l H2) as [B]. 
  destruct (classic(ColH A B A')).
  - pose proof (ColH_cut A B A' l H6 H3 H5).
    destruct H7. red. exists B. tauto. tauto.
  - exists B. split; auto.
    assert(cut l A A' \/ cut l B A') as [].
    { apply BetH_4 with H6; auto.
    apply cut_cof in H5.
    destruct H5 as [f1]. 
    pose proof (Theorem2_1 l A H2).
    destruct H7 as [f2[]].
    assert(f2=f). { apply H8; auto. }
    assert(f2=f1). { apply H8; tauto. } subst. 
    pose proof ((proj2_sig (Cid (Incid_4_1 A B A' H6)))) as [].
    set (proj1_sig (Cid (Incid_4_1 A B A' H6))) as f.
    assert(f=f1). { apply H10. tauto. }
    subst. auto. }
    tauto. apply exc_cut. tauto.
Qed.

(* 由Theorem2_1及cut_cof得 *)
Lemma Ipl_Cof : forall A B l, 
  Ipsilateral_L A B l -> exists f, Incid_P_F A f 
  /\ Incid_P_F B f /\ Incid_L_F l f.
Proof.
  intros.  
  destruct H as [P[]].
  destruct H,H0,H1,H2.
  destruct H3 as [I[]].
  destruct H4 as [I0[]].
  pose proof H5 as H5'.
  apply BetH_1_1 in H5 as [l0].
  pose proof H6 as H6'.
  apply BetH_1_1 in H6 as [l1].
  apply Theorem2_1 in H1 as [f[[H1]]].
  assert (Incid_L_F l0 f).
  { apply (Incid_6 l0 f P I); try tauto.
  apply BetH_diff23 in H5'. auto.
  apply H7 in H3. auto. }
  assert (Incid_L_F l1 f).
  { apply (Incid_6 l1 f P I0); try tauto.
  apply BetH_diff23 in H6'. auto.
  apply H7 in H4. auto. }
  exists f. destruct H5,H6.
  apply H9 in H5. apply H10 in H6.
  tauto.
Qed.

Lemma BetH_Ips_P : forall A B C D, BetH A C D 
  -> BetH B C D -> ~ BetH A C B. 
Proof.
  intros.  
  pose proof H. apply BetH_diff_P in H1.
  pose proof H0. apply BetH_diff_P in H2.
  pose proof H. apply BetH_1_1 in H3 as []. 
  pose proof H0. apply BetH_1_1 in H4 as []. 
  destruct H1 as [H1 [H1' H1'']].
  apply (line_eq C D x x0) in H1''; try tauto. subst.
  assert(ColH A C B). { exists x0; tauto. } 
  destruct H2 as [H2' ].
  intro. pose proof H6. apply BetH_diff_P in H7. 
  assert (BetH A B C /\ BetH A D C \/
     BetH A C B /\ BetH A D B \/
     BetH B A C /\ BetH B D C \/
     BetH B A D /\ BetH B C D \/
     BetH C A D /\ BetH C B D \/
     BetH A B D /\ BetH A C D).
  { apply lem3_T5 with (l:=x0); try tauto. }  
  destruct H8 as [H8|[H8|[H8|[H8|[H8|H8]]]]]; 
  destruct H8.
  - apply BetH_3 in H8. apply BetH_1_3 in H6. tauto.
  - apply BetH_1_3 in H9. 
    pose proof (lem2_T5 B C D A H0 H9) as [].
    apply Theorem4_2 in H10. 
    apply BetH_1_3 in H. tauto.
  - apply BetH_3 in H9. 
    apply BetH_1_3 in H0. tauto.
  - apply BetH_1_3 in H.
    apply BetH_1_3 in H8.
    pose proof (lem2_T5 D C A B H H8) as []. 
    apply Theorem4_2 in H10. tauto.
  - apply Theorem4_2 in H9. tauto. 
  - apply BetH_1_3 in H0. 
    apply BetH_1_3 in H8.
    pose proof (lem2_T5 D C B A H0 H8) as []. 
    apply Theorem4_2 in H10.
    apply BetH_1_3 in H6. tauto.
Qed.


Lemma ColH_notcut : forall A B C l, 
  ColH A B C -> cut l A B -> 
  cut l A C -> ~ cut l B C.
Proof.
  intros.
  intro. destruct H0 as [H0A [H0B]].
  destruct H1 as [H1A[H1B]].
  destruct H0 as [I[]]. 
  destruct H1 as [I0[]].
  destruct H as [l0].
  pose proof H3 as H3'.
  apply BetH_1_1 in H3' as [x].
  pose proof H3 as H3''.
  apply BetH_1_2 in H3.
  destruct (classic (I=I0)). 
  - subst. destruct H2 as [H2A[H2B]].
    destruct H2 as [I1[]]. 
    destruct (classic(I0=I1)).
    + subst. apply BetH_1_3 in H6. 
      apply (BetH_Ips_P A) in H6; auto. 
    + apply (line_eq I0 I1 l l0) in H7; auto.
      subst. tauto. 
      apply (line_eq A B l0 x) in H3; try tauto.
      subst. tauto. pose proof H6.
      apply BetH_1_2 in H8.
      apply BetH_1_1 in H6 as [].
      apply (line_eq B C l0 x0) in H8; try tauto.
      subst. tauto. 
  - apply (line_eq I I0 l l0) in H6; auto.
    subst. tauto. 
    apply (line_eq A B l0 x) in H3; try tauto.
    subst. tauto. pose proof H4.
    apply BetH_1_2 in H7.
    apply BetH_1_1 in H4 as [].
    apply (line_eq A C l0 x0) in H7; try tauto.
    subst. tauto.
Qed. 

Lemma lem_cut_BetH_4 : forall A B C L M N l, 
  ~ ColH A B C -> ~ Incid A l -> ~ Incid B l -> 
  ~ Incid C l ->  Incid L l ->  Incid N l -> Incid M l ->
  BetH L N M -> BetH A L B -> BetH A N C -> 
  BetH B M C -> False.
Proof.
  intros. assert(~ColH L M B). { 
  eapply unColH_t; eauto.
  apply BetH_1_2 in H6. auto. }
  assert(A<>L) as HAL. { IST. } 
  pose proof H7. 
  apply BetH_1_1 in H11 as [l1].
  pose proof H8.
  apply BetH_1_1 in H12 as [l0].
  pose proof H9. 
  apply BetH_1_1 in H13 as [l2].
  assert (~Incid L l0). { intro.
  apply (line_eq A L l1 l0) in HAL; try tauto.
  subst. apply H. exists l0; tauto. } 
  assert(C<>M) as HCM. { IST. } 
  assert (~Incid M l0). { intro.
  apply (line_eq C M l2 l0) in HCM; try tauto.
  subst. apply H. exists l0; tauto. } 
  assert(cut l0 L M). { 
  repeat split; auto. exists N. tauto. } 
  assert(~Incid B l0). {
  intro. apply H. exists l0; tauto. }
  pose proof H as H'.
  apply not_ColH in H'. pose proof H as H''.
  apply Incid_4_1 in H'' as [f[]].
  assert(Incid_L_F l1 f /\ Incid_L_F l0 f /\
  Incid_L_F l2 f) as [H18A[H18B H18C]].
  { repeat split. apply (Incid_6 l1 f A B); tauto.
    apply (Incid_6 l0 f A C); tauto.
    apply (Incid_6 l2 f B C); tauto. }
  assert(cut l0 L B \/ cut l0 M B) as [].
  { apply BetH_4 with H10; auto. 
  pose proof ((proj2_sig (Cid (Incid_4_1 L M B H10)))) as [].
  set (proj1_sig (Cid (Incid_4_1 L M B H10))) as f1.
  assert(f1=f). { apply H21. repeat split.
  apply H18A; tauto. apply H18C; tauto. tauto. } 
  subst. auto. }
  - destruct H20 as [H20A[H20B [P[]]]].
    assert(P<>A). { intro. subst.
    apply Theorem4_2 in H21. tauto. } 
    apply BetH_1_1 in H21 as [l'].
    assert(L<>B). { intro. subst. auto. }
    apply (line_eq L B l' l1) in H23; try tauto.
    subst. apply (line_eq P A l0 l1) in H22; try tauto.
    subst. tauto.  
  - destruct H20 as [H20A[H20B[P[]]]].
    assert(P<>C). { intro. subst. 
    apply BetH_3 in H9. tauto. }
    assert(B<>M). { IST. }
    apply BetH_1_1 in H21 as [l'].
    apply (line_eq B M l' l2) in H23; try tauto.
    subst. apply (line_eq P C l0 l2) in H22; try tauto.
    subst. tauto.
Qed.


Lemma cut_BetH_4 : forall A B C l,
  ~ ColH A B C -> cut l A B ->
  cut l A C -> ~ cut l B C.
Proof.
  intros. intro.
  destruct H0 as [H0A[H0B[L[]]]]. 
  destruct H2 as [H2A[H2B[M[]]]].
  destruct H1 as [H1A[H1B[N[]]]].
  assert(B<>M). { IST. }
  assert(A<>N). { IST. }
  assert(C<>N). { IST. }
  pose proof H3 as H3'.
  pose proof H4 as H4'.
  pose proof H5 as H5'.
  apply BetH_1_1 in H3 as [].
  apply BetH_1_1 in H4 as [].
  apply BetH_1_1 in H5 as [].
  assert(L<>M). { intro. subst.
  apply (line_eq B M x x0) in H6; try tauto.
  subst. apply H. exists x0; tauto. }
  assert(L<>N). { intro. subst.
  apply (line_eq A N x x1) in H7; try tauto.
  subst. apply H. exists x1; tauto. }
  assert(M<>N). { intro. subst.
  apply (line_eq C N x0 x1) in H8; try tauto.
  subst. apply H. exists x1; tauto. }
  assert( BetH L N M \/ BetH M L N \/ BetH L M N).
  { apply Theorem4_1; auto. exists l; auto. }
  destruct H12 as [H12|[H12|H12]].
  - apply (lem_cut_BetH_4 A B C L M N l); auto. 
  - apply (lem_cut_BetH_4 B C A M N L l); auto; 
    try (apply BetH_1_3; auto). n_ColH_P. 
  - apply (lem_cut_BetH_4 B A C L N M l); auto;
    try (apply BetH_1_3; auto). n_ColH_P.
Qed. 
 
Lemma Ipsilateral_L_notcut : forall A A' l,
  Ipsilateral_L A A' l -> 
  ~ Incid A l /\ ~ Incid A' l /\ ~ cut l A A'.
Proof.
  intros. destruct H as [P[]].
  repeat split; try (unfold cut in *; tauto).
  apply exc_cut in H,H0.
  destruct (classic(ColH P A A')). 
  - eapply ColH_notcut; eauto. 
  - eapply cut_BetH_4; eauto.
Qed.

Lemma Ip_L' : forall A B l (H : Ipsilateral_L A B l),
  Ipsilateral_L' A B l (proj1_sig (Cid (Ipl_Cof A B l H))).
Proof.
  intros. pose proof ((proj2_sig (Cid (Ipl_Cof A B l H)))).
  destruct H0 as [H0[]]. 
  pose proof H.
  apply Ipsilateral_L_notcut in H3. red. tauto.
Qed.


(* 一些关于Ipsilateral_L与Heteromeral_L的性质 *)


Lemma SamePoint_Ipsilateral_L : forall A l, ~Incid A l ->
  Ipsilateral_L A A l.
Proof.
  intros. pose proof (cut_exists A l H) as [].
  red. exists x. tauto.
Qed.

Lemma exc_Ipsilateral_L : forall A B l, Ipsilateral_L A B l 
  -> Ipsilateral_L B A l.
Proof.
  intros. red. destruct H as [P]. 
  exists P; tauto.
Qed.

(* Lemma exc_Heteromeral_L : forall A B l, 
  Heteromeral_L A B l -> Heteromeral_L B A l.
Proof.
  intros. apply exc_cut. auto.
Qed. 

 *)

(* 定理8：一平面上的每一直线a，把这平面上其余的点，分为具有下述性质的两个区域：
  一个区域的每一点A和另一区域的每一点B所决定的线段AB内，必含有直线a的一点；
   而同一个区域的任意两点A和A'所决定的线段AA'内，不含有直线a的点。 *)

Theorem Theorem8_1 : forall l C C' C'',
  Ipsilateral_L C' C l -> Heteromeral_L C'' C l -> 
  Heteromeral_L C' C'' l.
Proof.
  intros. pose proof H.
  apply Ipsilateral_L_notcut in H.
  destruct H as [H [H' H'']].
  red in H0.
  destruct (classic (ColH C'' C C')).
  - apply (ColH_cut C'' C C' l) in H2; auto.
    destruct H2. tauto. apply exc_cut. auto.
  - assert(cut l C'' C' \/ cut l C C') as [].
    { apply BetH_4 with H2; auto.
    apply cut_cof in H0.
    destruct H0 as [f].
    apply Ipl_Cof in H1 as [f1]. 
    pose proof (Theorem2_1 l C H').
    destruct H3 as [f2[]].
    assert(f2=f). { apply H4; tauto. }
    assert(f2=f1). { apply H4; tauto. } subst.
    pose proof ((proj2_sig (Cid (Incid_4_1 C'' C C' H2)))) as [].
    set (proj1_sig (Cid (Incid_4_1 C'' C C' H2))) as f.
    assert(f=f1). { apply H6. tauto. }
    subst. tauto. } 
    apply exc_cut. auto. apply exc_cut in H3. tauto.
Qed.

Theorem Theorem8_2 : forall l A A' B, 
  Heteromeral_L A B l ->
  Heteromeral_L A' B l -> Ipsilateral_L A A' l.
Proof.
  intros. exists B. auto. 
Qed.


Theorem Theorem8_3 : forall l A A' B, 
  Ipsilateral_L A B l ->
  Ipsilateral_L A' B l -> Ipsilateral_L A A' l.
Proof.
  intros. pose proof H as [P[]].
  pose proof H0 as [Q[]]. exists P.
  split; auto. apply exc_cut.
  apply (Theorem8_1 l Q P A'); auto.
  apply Theorem8_2 with (B:=B);
  apply exc_cut; auto.
Qed.


(* 定义：A和A'在直线l上点O的同侧 *)
Definition Ipsilateral_P A A' O := 
  A <> O /\ A' <> O  /\ ColH A O A' /\ ~ BetH A O A'.

(* 定义：A和B在直线l上点O的异侧 *)
Definition Heteromeral_P A B O :=  BetH A O B.

(* 一些关于Ipsilateral_P与Heteromeral_P的性质 *)

Lemma SamePoint_Ipsilateral_P : forall A B, 
  A<>B -> Ipsilateral_P A A B.
Proof.
  intros. red. repeat(split; auto).
  - pose proof (ColH_tP A B). ColH_P. 
  - intro. apply BetH_diff_P in H0. tauto.
Qed.

Lemma exc_Ipsilateral_P : forall A A' B, 
  Ipsilateral_P A A' B -> Ipsilateral_P A' A B.
Proof.
  intros. destruct H,H0,H1.
  repeat(split; auto). ColH_P.
  intro. apply BetH_1_3 in H3. tauto.
Qed.


(* Lemma BetH_Ipsilateral : forall A B C, BetH A B C
  -> Ipsilateral_P C B A.
Proof.
  intros. red. pose proof H.
  apply BetH_diff_P in H.
  destruct H as [H'[H]].
  pose proof H0. apply BetH_1_1 in H0.
  apply BetH_1_3 in H2. apply BetH_3 in H2.
  repeat(split; auto). ColH_P.
  intro. apply BetH_1_3 in H3. tauto.
Qed.

Lemma Is_He_P : forall A B C, 
  A<>B -> A<>C -> ColH A B C -> 
  Ipsilateral_P B C A \/ Heteromeral_P B C A.
Proof.
  intros. destruct (classic(B=C)).
  - subst. left. 
    apply SamePoint_Ipsilateral_P; auto.
  - assert(BetH A C B \/ BetH B A C \/ BetH A B C).
    { apply Theorem4_1; auto. }
    destruct H3. 
    + apply BetH_Ipsilateral in H3. auto.
    + destruct H3; auto. 
      apply BetH_Ipsilateral in H3.
      apply exc_Ipsilateral_P in H3. auto.
Qed.

Lemma Ipsilateral_P_B: forall A B C, 
  B<>C -> Ipsilateral_P B C A -> 
  BetH B C A \/ BetH C B A.
Proof.
  intros. apply Ipsilateral_P_SA in H0; tauto.
Qed.
 *)

Lemma Ipsilateral_P_SA : forall A B C,
  Ipsilateral_P A B C -> BetH A B C \/ BetH B A C \/ A=B.
Proof. 
  intros. destruct H as [HA[HB[]]].
  destruct (classic (A=B)); auto.
  assert(BetH A B C \/ BetH C A B \/ BetH A C B).
  { apply Theorem4_1; auto. }
  destruct H2; auto. destruct H2.
  apply BetH_1_3 in H2; tauto. tauto.
Qed. 


Lemma BetH_Ipsilateral_left : forall A B C A', 
  BetH A B C -> Ipsilateral_P A A' B -> BetH A' B C.
Proof.
  intros. apply Ipsilateral_P_SA in H0.
  destruct H0.
  - apply lem2_1_T5 with A; auto.
  - destruct H0.
    + apply (lem1_T5 A' A B C); auto.
    + subst; auto.
Qed. 

Lemma BetH_Ipsilateral_right : forall A B C C', 
  BetH A B C -> Ipsilateral_P C C' B -> BetH A B C'.
Proof.
  intros. apply BetH_1_3 in H.
  apply BetH_1_3. 
  eapply BetH_Ipsilateral_left; eauto.
Qed.


Lemma BetH_Ipsilateral_P : forall A B C A' C', 
  BetH A B C -> Ipsilateral_P A A' B
  -> Ipsilateral_P C C' B -> BetH A' B C'.
Proof.
  intros. apply BetH_Ipsilateral_right with C; auto.
  eapply BetH_Ipsilateral_left; eauto.
Qed.

(* 一直线上的每一点把这直线分成两条射线 *)

Proposition Common_Ipsilateral_P : forall A A' P B, 
  Ipsilateral_P A P B -> Ipsilateral_P A' P B -> 
  Ipsilateral_P A A' B.
Proof.
  intros. pose proof H. pose proof H0. 
  destruct H as [H [HA [HB HC]]].
  destruct H0 as [H0 [H0A [H0B H0C]]].
  destruct HB. destruct H0B.
  apply (line_eq P B x x0) in H0A; try tauto.
  subst. repeat(split; auto). 
  - exists x0; tauto.    
  - intro. destruct HC. 
    eapply BetH_Ipsilateral_P; eauto. 
    apply SamePoint_Ipsilateral_P. auto.
Qed. 

Proposition Heteromeral_Heteromeral_P : 
  forall A A' P B, Heteromeral_P A P B -> 
  Heteromeral_P A' P B -> Ipsilateral_P A A' B.
Proof.
  intros. red in H. red in H0. 
  pose proof H.
  pose proof H0.
  apply BetH_diff12 in H0.
  apply BetH_diff12 in H1.
  repeat split; auto.
  pose proof H.
  apply BetH_diff23 in H.
  apply BetH_1_1 in H2 as [l].
  apply BetH_1_1 in H3 as [l0].
  apply (line_eq B P l l0) in H; try tauto.
  subst. exists l0; tauto.
  apply BetH_Ips_P with (D := P); auto.
Qed. 


(* 若点A A'不属于同一组，则点B在线段A A'中 *)
Proposition Ipsilateral_Heteromeral_P : 
  forall A A' P B, Ipsilateral_P A P B -> 
  Heteromeral_P A' P B -> Heteromeral_P A A' B.
Proof.
  intros.
  apply BetH_1_3 in H0.
  eapply BetH_Ipsilateral_P; eauto.
  apply exc_Ipsilateral_P. auto.
  apply SamePoint_Ipsilateral_P.
  apply BetH_diff23 in H0. auto.
Qed.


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



Lemma BetH_Ipsilateral : forall A B C, BetH A B C
  -> Ipsilateral_P C B A.
Proof.
  intros. red. pose proof H.
  apply BetH_diff_P in H.
  destruct H as [H'[H]].
  pose proof H0. apply BetH_1_1 in H0.
  apply BetH_1_3 in H2. apply BetH_3 in H2.
  repeat(split; auto). ColH_P.
  intro. apply BetH_1_3 in H3. tauto.
Qed.




Require Import Lists.List.
Import ListNotations.
Require Import Arith.
Require Import Lia.

(* Parameter Point : Set. *)
Parameter dP : Point.

(* Axiom classicT : forall P:Prop, {P} + {~ P}. *)

(* ========== 线段组的定义 ========== *)

Class seg_group := {
  s_list : list Point;
  s_diff : forall m, m < length s_list - 1 -> 
           nth m s_list dP <> nth (m+1) s_list dP
}.

(* 循环索引：处理多边形的循环性质 *)

Definition cir_nth m (l : list Point) : Point := 
  nth (m mod (length l)) l dP.

(* Locate Term Nat.modulo. *)

(* ========== 多边形的定义 ========== *)

(* 多边形至少有3个顶点 *)
Class poly_f := {
  pg_fun : list Point;
  pg_f : Plane;
  pg_len : length pg_fun >= 3;
  pg_Cof : forall m, m < length pg_fun -> 
           Incid_P_F (nth m pg_fun dP) pg_f;
  pg_diff: forall m, m < length pg_fun ->
           cir_nth m pg_fun <> cir_nth (m+1) pg_fun
}.

(* ========== 简单多边形的定义 ========== *)

(* 两条边不相交的定义 *)
(* Definition disjoint A B C D := 
  ~ (exists P, (BetH A P B \/ P = A \/ P = B) /\ 
               (BetH C P D \/ P = C \/ P = D) ). *)

Class s_poly_f := {
  p_fun : list Point;
  p_f : Plane;
  p_len : length p_fun >= 3;
  p_Cof : forall m, m < length p_fun -> 
          Incid_P_F (nth m p_fun dP) p_f;
  (* 顶点各不相同 *)
  p_noteq : forall n m, n <> m -> n < length p_fun ->
            m < length p_fun ->
            nth n p_fun dP <> nth m p_fun dP;
  (* 边内不含顶点 *)
  p_notbet : forall n m,
             ~ BetH (cir_nth n p_fun) (cir_nth m p_fun) (cir_nth (n+1) p_fun);
  (* 任意两边不相交 *)
  p_notjoint : forall n m, 
               n < length p_fun -> m < length p_fun ->
               m <> n -> ~ (exists P,
                BetH (cir_nth n p_fun) P (cir_nth (n+1) p_fun) /\
                BetH (cir_nth m p_fun) P (cir_nth (m+1) p_fun))
}.

(* ========== 点与多边形的关系 ========== *)

(* 点A在简单多边形的某条边上（不含端点） *)
Definition P_bet_poly A (s_p: s_poly_f) := exists m, 
  BetH (cir_nth m (@p_fun s_p)) A (cir_nth (m+1) (@p_fun s_p)).

(* 点A是多边形的顶点 *)
Definition P_vertex_poly A (s_p: s_poly_f) := exists m,
  m < length (@p_fun s_p) /\ nth m (@p_fun s_p) dP = A.

(* 点A在简单多边形上 *)
Definition Incid_Poly A (s_p: s_poly_f) := 
  P_bet_poly A s_p \/ P_vertex_poly A s_p.

(* ========== 射线与多边形的交点 ========== *)

(* C D两点在AB所在直线的同侧 *)
Definition Ipsilateral_S A B C D := 
   A<>B /\ forall l, Incid A l -> Incid B l 
   -> Ipsilateral_L C D l.

(* C D两点在AB所在直线的异侧 *)
Definition Heteromeral_S A B C D :=  
  A<>B /\ forall l, Incid A l -> Incid B l -> 
  cut l C D.




(* 射线OA穿过简单多边形与简单多边形交于点P的三种情况 *)
Definition cross_poly (O A : Point) (s_p : s_poly_f) (P : Point) : Prop :=
    (* 共同条件：O不在简单多边形上，且P在射线OA上 *)
    ~Incid_Poly O s_p /\ Ipsilateral_P P A O 
    /\
    (* 情况1：P在某条边的内部 *)
    ((exists m, 
      BetH (cir_nth m (@p_fun s_p)) P (cir_nth (m+1) (@p_fun s_p)) /\
      Heteromeral_S O A (cir_nth m (@p_fun s_p)) (cir_nth (m+1) (@p_fun s_p)))
    \/ 
    (* 情况2：P是顶点，且相邻两边在射线两侧 *)
    (exists n, n < length (@p_fun s_p) /\
                nth n (@p_fun s_p) dP = P /\
                Heteromeral_S O A (cir_nth (n-1) (@p_fun s_p)) 
                                  (cir_nth (n+1) (@p_fun s_p)))
    \/
    (* 情况3：P是顶点，一条边在射线上，另一条边横跨射线 *)
    (exists n, n < length (@p_fun s_p) /\
               nth n (@p_fun s_p) dP = P /\
               Ipsilateral_P (cir_nth (n+1) (@p_fun s_p)) A O /\
               Heteromeral_S O A (cir_nth (n-1) (@p_fun s_p)) 
                                  (cir_nth (n+2) (@p_fun s_p)))).

(* 射线OA与简单多边形相交于P的五种情况 *)
Definition join_poly (O A : Point) (s_p : s_poly_f) (P : Point) : Prop :=
    (* 共同条件：O不在简单多边形上，且P在射线OA上，P在射线OA上 *)
    ~Incid_Poly O s_p /\ Ipsilateral_P P A O /\
      
    (* 情况1：P在某条边的内部 *)
    ((exists m,
    BetH (cir_nth m (@p_fun s_p)) P (cir_nth (m+1) (@p_fun s_p)) /\
    Heteromeral_S O A (cir_nth m (@p_fun s_p)) (cir_nth (m+1) (@p_fun s_p)))
    \/
    (* 情况2：P是顶点，且相邻两边在射线异侧 *)
    (exists n, n < length (@p_fun s_p) /\
                nth n (@p_fun s_p) dP = P /\
                Heteromeral_S O A (cir_nth (n-1) (@p_fun s_p)) 
                                  (cir_nth (n+1) (@p_fun s_p)))
    \/
    (* 情况3：射线穿过多边形的两个相邻顶点F和G，
      而且多边形的紧接着这两个顶点的其他两条边在这射线的异侧 *)
    (exists n, n < length (@p_fun s_p) /\
               nth n (@p_fun s_p) dP = P /\
               Ipsilateral_P (cir_nth (n+1) (@p_fun s_p)) A O /\
               Heteromeral_S O A (cir_nth (n-1) (@p_fun s_p)) 
                                  (cir_nth (n+2) (@p_fun s_p)))
    
    \/ 
     (* 情况4：P是顶点，且相邻两边在射线同侧 *)
    (exists n, n < length (@p_fun s_p) /\
                nth n (@p_fun s_p) dP = P /\
                Ipsilateral_S O A (cir_nth (n-1) (@p_fun s_p)) 
                                  (cir_nth (n+1) (@p_fun s_p)))  
    \/
    (* 情况5：射线穿过多边形的两个相邻顶点F和G，
      而且多边形的紧接着这两个顶点的其他两条边在这射线的同侧 *)
    (exists n, n < length (@p_fun s_p) /\
               nth n (@p_fun s_p) dP = P /\
               Ipsilateral_P (cir_nth (n+1) (@p_fun s_p)) A O /\
               Ipsilateral_S O A (cir_nth (n-1) (@p_fun s_p)) 
                                  (cir_nth (n+2) (@p_fun s_p)))). 

(* 射线OA与多边形交于点P，则P在多边形上 *)
Lemma join_poly_eq : forall s_p O A P, join_poly O A s_p P -> 
  ~Incid_Poly O s_p /\ Ipsilateral_P P A O /\ Incid_Poly P s_p.
Proof.
  intros. destruct H as [?[]].
  split; auto. split; auto. unfold Incid_Poly.
  destruct H1.
  - (* P在多边形边上 *)
    left. unfold P_bet_poly. destruct H1 as [m].
    exists m. tauto. 
  - (* P是顶点 *)
      right. destruct H1 as [? | [? | [? | ?]]];
      destruct H1 as [n]; exists n; tauto.
Qed. 



Lemma join_poly_dec : forall O A s_p P, 
  {join_poly O A s_p P} + {~join_poly O A s_p P}.
Proof. intros. apply classicT. Qed.


(* 使用filter直接过滤 *)
Definition collect_vertex_intersections (O A : Point) (s_p : s_poly_f) : list Point :=
  filter (fun P => 
    match join_poly_dec O A s_p P with
    | left _ => true
    | right _ => false
    end)
   (@p_fun s_p).

(* 定义边上交点的存在性条件 *)
Definition edge_has_intersection (O A : Point) (s_p : s_poly_f) (i : nat) (H : ~Incid_Poly O s_p): Prop :=
  exists P, 
    Ipsilateral_P P A O /\
    BetH (cir_nth i (@p_fun s_p)) P (cir_nth (i+1) (@p_fun s_p)) /\
    Heteromeral_S O A (cir_nth i (@p_fun s_p)) (cir_nth (i+1) (@p_fun s_p)).

(* 可判定性假设：判断边i是否有交点 *)
Lemma edge_has_intersection_dec : forall O A s_p i (H : ~Incid_Poly O s_p),
  {edge_has_intersection O A s_p i H} + {~edge_has_intersection O A s_p i H}.
Proof. intros. apply classicT. Qed.

(* 收集单条边上的交点 *)
Definition collect_edge_point (O A : Point) (s_p : s_poly_f) (i : nat) (HunIncid : ~Incid_Poly O s_p) : list Point :=
  match edge_has_intersection_dec O A s_p i HunIncid with
  | left H => [(proj1_sig (Cid H))]
  | right _ => nil
  end.

Lemma edge_has_intersection_join : forall s_p O A i (H : ~Incid_Poly O s_p)             
  (H1 : edge_has_intersection O A s_p i H), join_poly O A s_p (proj1_sig(Cid H1)).
Proof.
  intros. destruct (Cid H1) as [P].
  simpl. split; auto. split. try tauto. left. exists i. tauto.
Qed.

(* 遍历所有边，收集所有边上的交点 *)
Fixpoint collect_edge_intersections
  (O A : Point) (s_p : s_poly_f) (n : nat) (H : ~Incid_Poly O s_p): list Point :=
  match n with
  | 0 => []
  | S n' => 
      collect_edge_intersections O A s_p n' H ++ 
      collect_edge_point O A s_p n' H
  end.


(* 主函数：构造射线与多边形的所有交点 *)
Definition join_s_p_points (O A : Point) (s_p : s_poly_f) (H : ~Incid_Poly O s_p) : list Point := 
  let len := length (@p_fun s_p) in
  let vertex_pts := collect_vertex_intersections O A s_p in
  let edge_pts := collect_edge_intersections O A s_p (len) H in
  vertex_pts ++ edge_pts.


Lemma collect_edge_point_contains_P_complete : forall O A s_p i P (H : ~Incid_Poly O s_p),
    Ipsilateral_P P A O ->
    BetH (cir_nth i (@p_fun s_p)) P (cir_nth (i+1) (@p_fun s_p)) ->
    Heteromeral_S O A (cir_nth i (@p_fun s_p)) (cir_nth (i+1) (@p_fun s_p)) ->
    In P (collect_edge_point O A s_p i H).
Proof.
  intros O A s_p i P H Hipsilateral Hbet Hhete.
  unfold collect_edge_point.
  assert(edge_has_intersection O A s_p i H). {
  unfold edge_has_intersection. exists P. tauto.  }
  destruct (edge_has_intersection_dec O A s_p i) as [H_yes| ]; try tauto.
  simpl. left. 
  destruct (Cid H_yes) as [Q H_q].
  simpl.
  destruct H_q as [H_ip_Q [H_bet_Q H_het_Q]].
  admit. 
Admitted.

Lemma lem_in_collect_edge_intersections : forall O A s_p i n P (H : ~Incid_Poly O s_p),
    i < n ->
    In P (collect_edge_point O A s_p i H) ->
    In P (collect_edge_intersections O A s_p n H).
Proof.
  intros. induction n as [|n' IH].
  - inversion H0. (* apply lt_n_0 in H0. *)
  - simpl. apply in_app_iff.
    assert(i = n' \/ i < n') as []. lia.
    subst i. auto.
    apply IH in H2. auto.
Qed.

Lemma cir_nth_mod_eq : forall (l : list Point) i,
    let n := length l in
    n <> 0 ->
    i >= n ->
    cir_nth i l = cir_nth (i mod n) l.
Proof.
  intros.
  unfold cir_nth.
  (* 使用 Nat.mod_mod 和 Nat.mod_small 的性质 *)
  assert (Hmod: i mod n = i mod n mod n).
  { rewrite Nat.mod_mod; auto.  }
  replace (length l ) with n.
  rewrite <- Hmod; auto.
  reflexivity.
Qed.

Lemma mod_collect_edge_point : forall O A s_p P i (H : ~ Incid_Poly O s_p), 
   let n:= length (@p_fun s_p) in
   i >= n ->
   In P (collect_edge_point O A s_p i H) ->
   In P (collect_edge_point O A s_p (i mod n) H).
Proof.
  intros O A s_p P i H_not_in n H_ge H_in.
  (* 展开 collect_edge_point 的定义 *)
  unfold collect_edge_point in *.
  (* 分解 match 语句 *)
  destruct (edge_has_intersection_dec O A s_p i H_not_in) as [H_has_intersection | H_no_intersection].
  - (* 左边情况：存在交点 *)
    simpl in H_in.
    destruct H_in as [H_eq | H_false].
    + (* P 是 proj1_sig (Cid H_has_intersection) *)
      (* 需要证明在 i mod n 的情况下也有交点 *)
      assert (H_same_edge: edge_has_intersection O A s_p (i mod n) H_not_in).
      {
        unfold edge_has_intersection in *.
        destruct H_has_intersection as [P' [H_ip [H_bet H_heter]]].
        exists P'.
        split. auto.
        (* 使用 cir_nth 的模等式重写 *)
        admit.
      }
      destruct (edge_has_intersection_dec O A s_p (i mod n) H_not_in) as [H_mod_intersection | H_mod_no].
Admitted.


Lemma in_collect_edge_intersections : forall O A s_p i P (H : ~Incid_Poly O s_p),
   let n:= length (@p_fun s_p) in
    In P (collect_edge_point O A s_p i H) ->
    In P (collect_edge_intersections O A s_p n H).
Proof.
  intros. assert(i < n \/ i >= n) as []. lia.
  - eapply lem_in_collect_edge_intersections; eauto.
  - apply lem_in_collect_edge_intersections with (i := (i mod n)).
    + apply Nat.mod_upper_bound. pose proof (@p_len s_p). lia.
    + apply mod_collect_edge_point; auto.
Qed.


Lemma exists_collect_edge_point : forall O A s_p n P (H : ~Incid_Poly O s_p),
    In P (collect_edge_intersections O A s_p n H)
    -> exists i, i < n /\ 
       In P (collect_edge_point O A s_p i H).
Proof.
  intros O A s_p n P H Hin.
  (* 对n进行归纳 *)
  induction n as [|n' IH].
  - (* n = 0 *)
    destruct Hin. 
  - (* n = S n' *)
    simpl in Hin.
    apply in_app_iff in Hin as [].
    + apply IH in H0 as [i[]]. exists i. auto. 
    + exists n'. auto.
Qed.

Lemma pro_join_points : forall O A P s_p (H : ~Incid_Poly O s_p), 
  let L := (join_s_p_points O A s_p H) in
  join_poly O A s_p P -> In P L.
Proof.
  intros O A P s_p HunIncid L H. unfold L. pose proof H as H'.
   (* 分解join_poly的前提条件 *)
  destruct H as [HnotO [Hipsilateral Hcases]].
  apply in_app_iff. 
  (* 根据P的情况进行分类讨论 *)
  destruct Hcases as [Hcase1 | ].
  -  (* 情况1：P在某条边的内部 *)
    right.
    destruct Hcase1 as [m[?]].
    assert(In P (collect_edge_point O A s_p m HunIncid)).
    { apply collect_edge_point_contains_P_complete; auto. }
    apply in_collect_edge_intersections with (i := m); auto.
  - (* 情况2：P是顶点 *)
    left. apply filter_In.
    split.
    destruct H as [?|[?| [?|?]]];
    destruct H as [m[?[]]];
    apply nth_In with (d:=dP) in H;
    subst P; auto. 
    destruct (join_poly_dec O A s_p P); auto.
Qed.

Lemma pro_join_points' : forall O A P s_p (H: ~Incid_Poly O s_p), 
  let L := (join_s_p_points O A s_p H) in
  In P L -> join_poly O A s_p P.
Proof.
  intros. 
  apply in_app_iff in H0 as [].
  - (* 情况1：P是顶点 *) 
    apply filter_In in H0 as [].
    destruct (join_poly_dec O A s_p P); auto.
    discriminate H1.
  - (* 情况2：P在某条边的内部 *)
    apply exists_collect_edge_point in H0 as [i[]].
    unfold collect_edge_point in H1.
    destruct (edge_has_intersection_dec O A s_p i H).
    + pose proof (edge_has_intersection_join s_p O A i H e).
      simpl in H1.
      destruct H1. subst P; auto. 
      destruct H1. 
    + destruct H1. 
Qed.   




Lemma cross_is_join : forall s_p O A P , cross_poly O A s_p P 
  -> join_poly O A s_p P.
Proof.
  intros. unfold cross_poly in H. 
  unfold join_poly. tauto.
Qed.

Lemma cross_poly_eq : forall s_p O A P, cross_poly O A s_p P -> 
  Incid_Poly P s_p.
Proof.
  intros. destruct H as [?[]].
  unfold Incid_Poly.
  destruct H1.
  - (* P在多边形边上 *)
    left. unfold P_bet_poly. destruct H1 as [m].
    exists m. tauto. 
  - (* P是顶点 *)
      right. destruct H1 as [? | ?];
      destruct H1 as [n]; exists n; tauto.
Qed. 


Lemma cross_in_join : forall s_p O A P (H: ~Incid_Poly O s_p), cross_poly O A s_p P 
  ->  let L := (join_s_p_points O A s_p H) in
  In P L.
Proof.
  intros. apply pro_join_points, cross_is_join. auto.
Qed.


Lemma cross_poly_dec : forall O A s_p P, 
  {cross_poly O A s_p P} + {~ cross_poly O A s_p P}.
Proof. intros. apply classicT. Qed.


(* 使用filter直接过滤 *)
Definition collect_vertex_crosspts (O A : Point) (s_p : s_poly_f) : list Point :=
  filter (fun P => 
  match cross_poly_dec O A s_p P with
    | left _ => true
    | right _ => false
    end)
   (@p_fun s_p).

(* 定义边上交点的存在性条件 *)
Definition edge_has_crosspts (O A : Point) (s_p : s_poly_f) (i : nat) : Prop :=
  exists P, 
    Ipsilateral_P P A O /\
    BetH (cir_nth i (@p_fun s_p)) P (cir_nth (i+1) (@p_fun s_p)) /\
    Heteromeral_S O A (cir_nth i (@p_fun s_p)) (cir_nth (i+1) (@p_fun s_p)).

(* 可判定性假设：判断边i是否有交点 *)
Axiom edge_has_crosspts_dec : forall O A s_p i,
  {edge_has_crosspts O A s_p i} + {~ edge_has_crosspts O A s_p i}.

(* 收集单条边上的交点 *)
Definition collect_edge_crosspoints (O A : Point) (s_p : s_poly_f) (i : nat) : list Point :=
  match edge_has_crosspts_dec O A s_p i with
  | left H => [(proj1_sig (Cid H))]
  | right _ => nil
  end.

(* 遍历所有边，收集所有边上的交点 *)
Fixpoint collect_edge_crosspts
  (O A : Point) (s_p : s_poly_f) (n : nat) : list Point :=
  match n with
  | 0 => []
  | S n' => 
      collect_edge_crosspts O A s_p n' ++ 
      collect_edge_crosspoints O A s_p n'
  end.


(* 主函数：构造射线与多边形的所有交点 *)
Definition cross_s_p_points (O A : Point) (s_p : s_poly_f) : list Point := 
  let len := length (@p_fun s_p) in
  let vertex_pts := collect_vertex_crosspts O A s_p in
  let edge_pts := collect_edge_crosspts O A s_p (len) in
  vertex_pts ++ edge_pts.


Definition cross_count (s_p : s_poly_f) (O A : Point) : nat :=
  length (cross_s_p_points O A s_p).

Lemma lem_in_collect_edge_crosspts : forall O A s_p i n P (H : ~Incid_Poly O s_p),
    i < n ->
    In P (collect_edge_crosspoints O A s_p i) ->
    In P (collect_edge_crosspts O A s_p n).
Proof.
  intros. induction n as [|n' IH].
  - inversion H0. (* apply lt_n_0 in H0. *)
  - simpl. apply in_app_iff.
    assert(i = n' \/ i < n') as []. lia.
    subst i. auto.
    apply IH in H2. auto.
Qed.


Lemma in_collect_edge_crosspoints : forall O A s_p i P (H : ~Incid_Poly O s_p),
   let n:= length (@p_fun s_p) in
    In P (collect_edge_crosspoints O A s_p i) ->
    In P (collect_edge_crosspts O A s_p n).
Proof.
  intros. assert(i < n \/ i >= n) as []. lia.
  - eapply lem_in_collect_edge_crosspts; eauto.
  - apply lem_in_collect_edge_crosspts with (i := (i mod n)); auto.
    + apply Nat.mod_upper_bound. pose proof (@p_len s_p). lia.
    + admit.
Admitted.


Lemma exists_collect_edge_crosspoint : forall O A s_p n P (H : ~Incid_Poly O s_p),
    In P (collect_edge_crosspts O A s_p n)
    -> exists i, i < n /\ 
       In P (collect_edge_crosspoints O A s_p i).
Proof.
  intros O A s_p n P H Hin.
  (* 对n进行归纳 *)
  induction n as [|n' IH].
  - (* n = 0 *)
    destruct Hin. 
  - (* n = S n' *)
    simpl in Hin.
    apply in_app_iff in Hin as [].
    + apply IH in H0 as [i[]]. exists i. auto. 
    + exists n'. auto.
Qed. 

Lemma collect_edge_point_contains_crossP : forall O A s_p i P (H : ~Incid_Poly O s_p),
    Ipsilateral_P P A O ->
    BetH (cir_nth i (@p_fun s_p)) P (cir_nth (i+1) (@p_fun s_p)) ->
    Heteromeral_S O A (cir_nth i (@p_fun s_p)) (cir_nth (i+1) (@p_fun s_p)) ->
    In P (collect_edge_crosspoints O A s_p i).
Proof.
  intros O A s_p i P H Hipsilateral Hbet Hhete.
  unfold collect_edge_crosspoints.
  assert(edge_has_crosspts O A s_p i). {
  unfold edge_has_crosspts. exists P. tauto. }
  destruct (edge_has_crosspts_dec O A s_p i) as [H_yes| ]; try tauto.
  simpl. left. 
  destruct (Cid H_yes) as [Q H_q].
  simpl.
  destruct H_q as [H_ip_Q [H_bet_Q H_het_Q]].
  admit. 
Admitted.

Lemma pro_cross_points : forall O A P s_p (H : ~Incid_Poly O s_p), 
  let L := (cross_s_p_points O A s_p) in
  cross_poly O A s_p P -> In P L.
Proof.
  intros O A P s_p HunIncid L H. unfold L. pose proof H as H'.
   (* 分解join_poly的前提条件 *)
  destruct H as [HnotO [Hipsilateral Hcases]].
  apply in_app_iff. 
  (* 根据P的情况进行分类讨论 *)
  destruct Hcases as [Hcase1 | ].
  -  (* 情况1：P在某条边的内部 *)
    right.
    destruct Hcase1 as [m[?]].
    assert(In P (collect_edge_crosspoints O A s_p m)).
    { apply collect_edge_point_contains_crossP; auto. }
    apply in_collect_edge_crosspoints with (i := m); auto.
  - (* 情况2：P是顶点 *)
    left. apply filter_In.
    split.
    destruct H;
    destruct H as [m[?[]]];
    apply nth_In with (d:=dP) in H;
    subst P; auto.
    destruct (cross_poly_dec O A s_p P); auto. 
Qed.

Lemma edge_has_intersection_cross : forall s_p O A i (H : ~Incid_Poly O s_p)             
  (H1 : edge_has_crosspts O A s_p i), cross_poly O A s_p (proj1_sig(Cid H1)).
Proof.
  intros. destruct (Cid H1) as [P].
  simpl. split; auto. split. try tauto. left. exists i. tauto.
Qed.


Lemma pro_cross_points' : forall O A P s_p (H: ~Incid_Poly O s_p), 
  let L := (cross_s_p_points O A s_p) in
  In P L -> cross_poly O A s_p P.
Proof.
  intros. 
  apply in_app_iff in H0 as [].
  - (* 情况1：P是顶点 *) 
    apply filter_In in H0 as [].
    destruct (cross_poly_dec O A s_p P); auto.
    discriminate H1.
  - (* 情况2：P在某条边的内部 *)
    apply exists_collect_edge_crosspoint in H0 as [i[]]; auto.
    unfold collect_edge_crosspoints in H1.
    destruct (edge_has_crosspts_dec O A s_p i).
    + pose proof (edge_has_intersection_cross s_p O A i H e).
      simpl in H1.
      destruct H1. subst P; auto. 
      destruct H1. 
    + destruct H1. 
Qed.   

(* Inductive join_poly (O A : Point) (s_p : s_poly_f) (P : Point) : Prop :=
  (* 情况1：P在某条边的内部 *)
  | join_poly_edge : 
      Ipsilateral_P P A O -> 
      P_bet_poly P s_p -> 
      join_poly O A s_p P
  (* 情况2：P是顶点，且相邻两边在射线两侧 *)
  | join_poly_vertex_cross : 
      forall n, n < length (@p_fun s_p) ->
      Ipsilateral_P P A O -> 
      nth n (@p_fun s_p) dP = P ->
      Heteromeral_S O A (cir_nth (n-1) (@p_fun s_p)) (cir_nth (n+1) (@p_fun s_p)) ->
      join_poly O A s_p P
  (* 情况3：P是顶点，一条边在射线上，另一条边横跨射线 *)
  | join_poly_vertex_touch : 
      forall n, n < length (@p_fun s_p) ->
      Ipsilateral_P P A O -> 
      cir_nth n (@p_fun s_p) = P ->
      Ipsilateral_P (cir_nth (n+1) (@p_fun s_p)) A O ->
      Heteromeral_S O A (cir_nth (n-1) (@p_fun s_p)) (cir_nth (n+2) (@p_fun s_p)) ->
      join_poly O A s_p P. *)



(* ========== 辅助引理 ========== *)

(* Definition first_join_point P O A s_p :=  cross_poly O A s_p P 
  /\  (forall Q, BetH O Q P -> ~ cross_poly O A s_p Q).

(* 如果存在交点，那么在射线OA上存在最靠近O的交点 *)
Lemma exists_first_join : forall s_p O A,
  (exists P, cross_poly O A s_p P) ->
  exists P, first_join_point P O A s_p.
Proof.
  intros.
Admitted.

Lemma first_join_diff : forall s_p O A P, 
  first_join_point P O A s_p -> O <>P.
Proof.
    intros. destruct H. destruct H.
    destruct H; auto. 
Qed. *)




(* ========== 计算射线穿过多边形的次数 ========== *)


(* 归纳法计算交点个数 *)

(* Fixpoint count_intersections_fuel (fuel : nat) (s_p : s_poly_f) (O A : Point) : nat :=
  match fuel with
  | 0 => 0  (* 燃料耗尽，停止递归 *)
  | S fuel' => (* fuel' 是比当前fuel小1的新燃料值 *)
      match classicT (exists P, cross_poly O A s_p P) with
      | left Hex =>
          (* 首先，利用exists_first_join引理和选择公理Cid获取第一个交点P及其证明 *)
          let P_sig := Cid (exists_first_join s_p O A Hex) in
          let P := proj1_sig P_sig in
          (* H_fp 是 first_join_point P O A s_p 的证明 *)
          let H_fp := proj2_sig P_sig in
          (* 使用first_join_diff引理证明 O <> P *)
          let H_neq := first_join_diff s_p O A P H_fp in
          (* 根据BetH_2公理，存在点B使得BetH O P B，这里用H_neq证明O<>P *)
          let B_sig := Cid (BetH_2 O P H_neq) in
          let B := proj1_sig B_sig in
          (* 递归调用，燃料减1，交点计数加1 *)
          S (count_intersections_fuel fuel' s_p P B)
      | right _ => 0  (* 不存在更多交点，返回0 *)
      end
  end. *)


(* 实际的交点个数：使用足够大的fuel *)
(* Definition join_count (s_p : s_poly_f) (O A : Point) : nat :=
  count_intersections_fuel (length (@p_fun s_p) * 2) s_p O A.  *)



(* ========== 奇偶性 ========== *)

Inductive even : nat -> Prop :=
  | ev_0 : even 0
  | ev_SS (n : nat) (H : even n) : even (S (S n)).

Definition odd n := ~ even n.

(* 奇偶性的基本性质 *)
Lemma ev_or_odd : forall n, even n \/ odd n.
Proof.
  intro n. induction n as [|n' IH].
Admitted.

Lemma not_ev_odd : forall n, ~ even n -> odd n.
Proof. intros. auto. Qed.

Lemma not_odd_ev : forall n, ~ odd n -> even n.
Proof.
  intros n H. destruct (ev_or_odd n); auto.
  unfold odd in H. tauto.
Qed.

(* ========== 内点和外点的定义 ========== *)

(* 主要引理：从同一点出发的射线穿过多边形次数奇偶性相同 *)
Lemma ray_parity_lemma_even : forall (s_p : s_poly_f) (O A B : Point),
  ~ Incid_Poly O s_p ->
  (even (cross_count s_p O A) ->
   even (cross_count s_p O B)).
Proof.
  intros s_p O A B HnotOnPoly.
Admitted.

Lemma ray_parity_lemma_odd : forall (s_p : s_poly_f) (O A B : Point),
  ~ Incid_Poly O s_p ->
  (odd (cross_count s_p O A) ->
   odd (cross_count s_p O B)).
Proof.
  intros. destruct (ev_or_odd (cross_count s_p O B)); auto.
  apply (ray_parity_lemma_even s_p O B A) in H1; auto. 
  red in H0. tauto.
Qed.

Corollary all_even_if_one_even : forall (s_p : s_poly_f) (O A : Point),
  O <> A -> ~ Incid_Poly O s_p ->
  even (cross_count s_p O A) ->
  forall B, O <> B -> even (cross_count s_p O B).
Proof.
  intros.
  eapply ray_parity_lemma_even; eauto.
Qed.

(* 推论：如果一条射线穿过奇数次，那么所有射线都穿过奇数次 *)
Corollary all_odd_if_one_odd : forall (s_p : s_poly_f) (O A : Point),
  O <> A -> ~ Incid_Poly O s_p ->
  odd (cross_count s_p O A) ->
  forall B, O <> B -> odd (cross_count s_p O B).
Proof.
  intros.
  eapply ray_parity_lemma_odd; eauto.
Qed.

Theorem Lemma1 : forall (s_p : s_poly_f) (O : Point),
  ~ Incid_Poly O s_p ->
  (forall A, O <> A -> even (cross_count s_p O A)) \/
   ( forall A, O <> A -> odd (cross_count s_p O A)).
Proof.
  intros s_p O HnotOnPoly. 
  (* 选择任意一条参考射线，比如使用默认点dP作为方向 *)
  destruct (classic (exists A, even (cross_count s_p O A))) as [Hsome_even|Hnone_even].
  - (* 如果存在偶数次穿过的射线 *)
    left; intros.
    destruct Hsome_even as [B Heven].
    apply (ray_parity_lemma_even s_p O B A HnotOnPoly) in Heven.
    exact Heven.
  - (* 否则所有射线都穿过奇数次 *)
    right. intros.
    (* 证明奇数情况 *)
    destruct (ev_or_odd (cross_count s_p O A)); auto.
    destruct Hnone_even. exists A. auto.
Qed.


(* O是简单多边形的内点：从O出发的任意射线穿过多边形奇数次 *)
Definition in_poly (O : Point) (s_p : s_poly_f) := 
  ~ Incid_Poly O s_p /\
  forall A, O <> A -> odd (cross_count s_p O A).

(* O是简单多边形的外点：不在多边形上且不是内点 *)
Definition out_poly (O : Point) (s_p : s_poly_f) := 
  ~ Incid_Poly O s_p /\
  (forall A, O <> A -> even (cross_count s_p O A)).


Corollary Cor_Lemma1 : forall s_p P, ~ Incid_Poly P s_p -> 
  in_poly P s_p \/ out_poly P s_p.
Proof.
  intros. pose proof (Lemma1 s_p P H) as [].
  right. red. auto.
  left. red. auto.
Qed.


Corollary exists_diff_P : forall A: Point, exists B, A <> B.
Proof.
  intros. pose proof (Incid_3_1 l0).
  destruct H,H,H.
  destruct (classic (A=x)).
  - subst. exists x0; auto.
  - exists x; auto.
Qed.


Lemma in_not_out : forall P s_p, in_poly P s_p -> ~ out_poly P s_p.
Proof.
  intros. destruct H. intro. destruct H1. 
  pose proof (exists_diff_P P) as [A].
  pose proof (H0 A H3). pose proof (H2 A H3).
  red in H4. tauto. 
Qed.

Definition map_list (L1 L2 : list Point) := length L1  = length L2 /\ 
  (forall P, In P L1 -> In P L2) /\
  (forall P, In P L2 -> In P L1).

Lemma T6_apply : forall s_p O A (H: ~Incid_Poly O s_p), let L := (join_s_p_points O A s_p H) in
  let n := length L in 
  exists L', map_list L L' /\  (forall i j k,
  i < n -> j < n -> k < n -> 
  i < j < k -> BetH (nth i L' dP) (nth j L' dP) (nth k L' dP)).
Proof.
  intros. 
Admitted.


Lemma T6_inver : forall L, 
  let n := length L in 
  (forall i j k,
  i < n -> j < n -> k < n -> 
  i < j < k -> BetH (nth i L dP) (nth j L dP) (nth k L dP)) ->
  (forall i j k,
  i < n -> j < n -> k < n -> 
  BetH (nth i L dP) (nth j L dP) (nth k L dP) ->  i < j < k \/ k < j < i).
Proof.
  intros. assert(i<j \/ i=j \/ i > j). lia.  
  assert(j < k \/ j=k \/ j > k). lia. 
  destruct H4 as [?|[?|?]]; 
  destruct H5 as [?|[?|?]]; auto.
  - (* i < j 但 j = k *)
    exfalso.
    subst k.
    (* 当 j = k 时，BetH A B B 不可能成立，除非 B = B，但这与 BetH 的性质矛盾 *)
    apply BetH_diff23 in H3.
    contradiction.
  - (* i < j 但 j > k *)
    assert (Hkj : k < j) by lia.
    assert(i < k \/ i = k \/ i > k) as [?|[?|?]]. lia.
    + assert (Horder2 : i < k < j) by lia.
      apply H in Horder2; auto.
      apply BetH_3 in H3. apply BetH_1_3 in Horder2. tauto.
    + subst i. apply BetH_1_2 in H3. tauto.
    + assert (Horder2 : k < i < j) by lia.
      apply H in Horder2; auto.
      apply BetH_3 in Horder2. tauto.
  - (* j < k 但 i = j *)
    subst i.
    (* 当 i = j 时，BetH A A C 不可能成立 *)
    apply BetH_diff12 in H3.
    contradiction.
  - (* i = j 且 j = k *)
    subst i.
    apply BetH_diff12 in H3.
    contradiction.
  - (* i = j 且 j > k *)
    subst i.
    apply BetH_diff12 in H3.
    contradiction.
  - (* j < k 但 i > j *)
    assert(i < k \/ i = k \/ i > k) as [?|[?|?]]. lia.
    + assert (Horder2 : j < i < k) by lia.
      apply H in Horder2; auto.
      apply BetH_1_3, BetH_3 in Horder2. tauto.
    + subst i. apply BetH_1_2 in H3. tauto.
    + assert (Horder2 : j < k < i) by lia.
      apply H in Horder2; auto.
      apply BetH_3 in H3. tauto.
  - (* i > j 且 j = k *)
    subst j. apply BetH_diff23 in H3. tauto.
Qed.


Theorem Lemma2 : forall s_p O F (H: ~Incid_Poly O s_p), cross_poly O F s_p F -> exists F1 G1,
  Ipsilateral_P F1 F O /\ Ipsilateral_P G1 F O /\ BetH F1 F G1 /\ 
  (forall P, BetH F1 P F -> ~join_poly O F s_p P) /\ 
  (forall P, BetH F P G1 -> ~join_poly O F s_p P).
Proof.
  intros. set (join_s_p_points O F s_p H) as L.
  assert(O<>F) as HOF.
  { destruct H0 as [?[]]. red in H1. IST. }
  apply cross_in_join with (H:=H) in H0.
  destruct (T6_apply s_p O F H) as [L'[]].
  destruct H1 as [?[]].
  apply H3 in H0.
  apply In_nth with (d:=dP) in H0 as [m[]].
  assert(m=(length L' - 1) \/ 0 < m < length L' - 1 \/ m = 0) as [? |[?|?]]. lia.
  - set (nth (m-1) L' dP) as F1.
    assert(forall P, BetH F1 F P -> ~join_poly O F s_p P).
    { intros. intro. apply pro_join_points with (H:=H) in H8.
      apply H3, In_nth with (d:=dP) in H8 as [k[]].
      subst P. subst F. apply T6_inver in H7; auto.
      destruct H7. subst m. 
      admit. admit.
      rewrite <- H1; auto. lia. 
    }
    assert(F1<>F). { admit. }
    apply BetH_2 in H8 as [G].
    assert(In F1 L'). { apply nth_In. lia. }
    apply H4 in H9. 
    assert(Ipsilateral_P F1 F O).
    { apply pro_join_points' in H9. 
      red in H9. tauto.
    }
    exists F1,G. split; auto.
    split. admit.
    split; auto.  split; intros.
    + intro. apply pro_join_points with (H:=H) in H12.
      apply H3, In_nth with (d:=dP) in H12 as [k[]].
      subst P. subst F. apply T6_inver in H11 as []; auto.
      admit. admit. rewrite <- H1; auto. lia.
    + apply H7. apply BetH_1_3 in H8,H11. 
      apply BetH_1_3. apply lem2_T5 with (A:=G); auto.
  - set (nth (m-1) L' dP) as F1.
    set (nth (m+1) L' dP) as G1.
    assert(In F1 L /\ In G1 L) as []. 
    { split; apply H4; apply nth_In; lia. }
    apply pro_join_points' in H7,H8; auto.
    exists F1,G1. split. red in H7. tauto.
    split. red in H8. tauto.
    split. subst F. apply H2; try lia. 
    split; intros; intro; apply pro_join_points with (H:=H)in H10;
    apply H3 in H10; apply In_nth with (d:=dP) in H10 as [k[]];
    subst P; subst F; apply T6_inver in H9 as []; auto;
    admit; admit; rewrite <- H1; auto; lia.
  - assert(length L' =  1 \/ length L' > 1) as []. lia.
    + (* 只有一个交点F *)
      pose proof (BetH_2 O F HOF) as [G1].
      pose proof (Theorem3 O F HOF) as [F1].
      exists F1,G1.
      split. apply BetH_Ipsilateral in H9.
      apply exc_Ipsilateral_P; auto.
      split. apply BetH_Ipsilateral in H8; auto.
      split. apply lem2_T5 with (A:=O); auto.
      split; intros; intro;
      apply pro_join_points with (H:=H) in H11;
      apply H3 in H11; admit.
    + set (nth (m+1) L' dP) as G1.
      assert(Ipsilateral_P G1 F O).
      { assert(In G1 L'). { apply nth_In. lia. }
        apply H4 in H8. apply pro_join_points' in H8. 
        red in H8. tauto.
      }
      apply Ipsilateral_P_SA in H8 as [? |[|]].
      * assert(forall P, BetH O P F -> ~join_poly O F s_p P).
        { intros. intro. 
          assert(BetH P F G1).
          { apply BetH_1_3 in H8.
            apply lem2_T5 with (A:=O); auto. 
          }
          apply pro_join_points with (H:=H) in H10.
          apply H3, In_nth with (d:=dP) in H10 as [k[]].
          subst P. subst F. apply T6_inver in H11; auto.
          destruct H11; subst m. 
          admit. admit.
          rewrite <- H1; auto. subst m. lia.
        }
        pose proof (Theorem3 O F HOF) as [F1].
        exists F1,G1.
        split. apply BetH_Ipsilateral in H10.
        apply exc_Ipsilateral_P; auto.
        split. apply BetH_1_3, BetH_Ipsilateral in H8; auto.
        split. apply BetH_1_3 in H8.
        apply lem2_T5 with (A:=O); auto.
        split; intros. apply H9.
        apply BetH_1_3 in H10,H11. apply BetH_1_3.
        apply lem2_T5 with (C:=F1); auto.
        intro. apply pro_join_points with (H:=H) in H12.
        apply H3, In_nth with (d:=dP) in H12 as [k[]].
        subst P. subst F. apply T6_inver in H11; auto.
        destruct H11; subst m. 
        admit. admit.
        rewrite <- H1; auto. subst m. lia.
      * assert(forall P, BetH P F G1 -> ~join_poly O F s_p P).
        { intros. intro. 
          apply pro_join_points with (H:=H) in H10.
          apply H3, In_nth with (d:=dP) in H10 as [k[]].
          subst P. subst F. apply T6_inver in H9; auto.
          destruct H9; subst m. 
          admit. admit.
          rewrite <- H1; auto. subst m. lia.
        }
        assert(G1<>F). { admit. }  
        apply BetH_2 in H10 as [F1].
        apply BetH_1_3 in H10.
        exists F1,G1. split.
        admit. split. 
        apply exc_Ipsilateral_P. apply BetH_Ipsilateral.
        apply BetH_1_3; auto.
        split; auto. 
        split; intros. apply H9.
        apply lem2_T5 with (A:=F1); auto.
        intro. apply pro_join_points with (H:=H) in H12.
        apply H3, In_nth with (d:=dP) in H12 as [k[]].
        subst P. subst F. apply T6_inver in H11; auto.
        destruct H11; subst m. 
        admit. admit.
        rewrite <- H1; auto. subst m. lia.
Admitted.

Lemma Heteromeral_S_ColH' : forall A B C D E, 
  Heteromeral_S A B C D -> A<>E -> 
  ColH A B E -> Heteromeral_S A E C D.
Proof.
  intros. destruct H.
  split; auto.
  intros. apply H2; auto.
  apply Incid_1 in H0 as [l0[]].
  assert(l0=l). { apply H5. tauto. }
  destruct H1. assert(l0=x).
  { apply H5. tauto. }
  subst. tauto.
Qed.

 
Lemma exc_Heteromeral_S' : forall A B C D, 
  Heteromeral_S A B C D -> 
  Heteromeral_S B A C D.
Proof.
  intros. red. destruct H; auto.
Qed.

Lemma cross_eq : forall s_p A B P,
  BetH A B P -> ~ Incid_Poly A s_p -> ~ Incid_Poly B s_p -> 
  (forall Q, BetH A Q B -> ~ Incid_Poly Q s_p) ->
  let L1 := (cross_s_p_points A P s_p) in
  let L2 := (cross_s_p_points B P s_p) in
  forall P, In P L1 <-> In P L2.
Proof.
  intros. split; intro.
  - apply pro_cross_points' in H3; auto.
      apply pro_cross_points; auto.
      assert(Ipsilateral_P P0 P B).
      { apply Heteromeral_Heteromeral_P with A; red;
        apply BetH_1_3; auto. 
        assert(Ipsilateral_P P0 B A).
        { apply Common_Ipsilateral_P with P.
          red in H3. tauto. apply exc_Ipsilateral_P.
          apply BetH_Ipsilateral in H. auto.
        }
        apply Ipsilateral_P_SA in H4 as [? | [?| ?]]; 
        try apply BetH_1_3 in H4; auto.
        apply H2 in H4. apply cross_poly_eq in H3. tauto.
        apply cross_poly_eq in H3. subst P0. tauto.
      }
      destruct H3 as [?[]].
      split; auto. split; auto. 
      destruct H6 as [? | [? | ?]].
      + destruct H6 as [m[]].
        left. exists m. split; auto.
        apply exc_Heteromeral_S'.
        apply Heteromeral_S_ColH' with A. 
        apply exc_Heteromeral_S'; auto.
        apply BetH_diff23 in H. auto.
        apply BetH_1_1 in H. ColH_P. 
      + destruct H6 as [m[?[]]]. right. left.
        exists m. split; auto. split; auto.
        apply exc_Heteromeral_S'.
        apply Heteromeral_S_ColH' with A. 
        apply exc_Heteromeral_S'; auto.
        apply BetH_diff23 in H. auto.
        apply BetH_1_1 in H. ColH_P.
      + destruct H6 as [m[?[?[]]]]. right. right.
        exists m. split; auto. split; auto.
        split; auto. admit.
        apply exc_Heteromeral_S'.
        apply Heteromeral_S_ColH' with A. 
        apply exc_Heteromeral_S'; auto.
        apply BetH_diff23 in H. auto.
        apply BetH_1_1 in H. ColH_P.
  - apply pro_cross_points' in H3; auto.
    apply pro_cross_points; auto.
    assert(Ipsilateral_P P0 P A).
    { admit. }
    destruct H3 as [?[]].
    split; auto. split; auto. 
    destruct H6 as [? | [? | ?]].
    + destruct H6 as [m[]].
      left. exists m. split; auto.
      apply exc_Heteromeral_S'.
      apply Heteromeral_S_ColH' with B. 
      apply exc_Heteromeral_S'; auto.
      apply BetH_1_2 in H. auto.
      apply BetH_1_1 in H. ColH_P. 
    + destruct H6 as [m[?[]]]. right. left.
      exists m. split; auto. split; auto.
      apply exc_Heteromeral_S'.
      apply Heteromeral_S_ColH' with B. 
      apply exc_Heteromeral_S'; auto.
      apply BetH_1_2 in H. auto.
      apply BetH_1_1 in H. ColH_P.
    + destruct H6 as [m[?[?[]]]]. right. right.
      exists m. split; auto. split; auto.
      split; auto. admit.
      apply exc_Heteromeral_S'.
      apply Heteromeral_S_ColH' with B. 
      apply exc_Heteromeral_S'; auto.
      apply BetH_1_2 in H. auto.
      apply BetH_1_1 in H. ColH_P.
Admitted.


Lemma cross_list_diff : forall s_p O A,
 let L := cross_s_p_points s_p O A in
 forall m n, m < length L -> n < length L -> m <> n ->
 nth m L dP <> nth n L dP.
Proof.
  intros. 
Admitted. 

Lemma cross_count_eq : forall s_p A B P,
  BetH A B P -> ~ Incid_Poly A s_p -> ~ Incid_Poly B s_p -> 
  (forall Q, BetH A Q B -> ~ Incid_Poly Q s_p) ->
  let L1 := (cross_s_p_points A P s_p) in
  let L2 := (cross_s_p_points B P s_p) in
  length L1 = length L2.
Proof.
  intros. assert(forall P, In P L1 <-> In P L2).
  apply cross_eq; auto.
Admitted.




Lemma five_points_beth : forall A B C D P, BetH A B D -> 
  BetH A C D -> BetH B P C -> BetH A P D.
Proof.
Admitted.

Corollary Cor1_Lemma2 : forall s_p A B, A <> B ->  
  (forall P, BetH A P B -> ~ Incid_Poly P s_p) -> 
  (forall P, BetH A P B -> in_poly P s_p) \/ (forall P, BetH A P B -> out_poly P s_p).
Proof.
  intros. pose proof (Theorem3 A B H) as [M].
  pose proof (H0 M H1).
  pose proof (Lemma1 s_p M H2) as [].
  - right. intros. 
    destruct (classic (M = P)).
    * subst. red. auto.
    * pose proof (BetH_2 M P H5) as [G].
      assert((cross_count s_p M G) = (cross_count s_p P G)).
      eapply cross_count_eq; eauto.
      intros. apply H0. eapply five_points_beth with (B:=M) (C:=P); eauto.
      red. split; auto. apply (all_even_if_one_even s_p P G); auto.
      apply BetH_diff23 in H6; auto. rewrite <- H7.
      apply H3. apply BetH_1_2 in H6; auto.
  - left. intros. 
    destruct (classic (M = P)).
    * subst. red. auto.
    * pose proof (BetH_2 M P H5) as [G].
      assert((cross_count s_p M G) = (cross_count s_p P G)).
      eapply cross_count_eq; eauto.
      intros. apply H0. eapply five_points_beth with (B:=M) (C:=P); eauto.
      red. split; auto. apply (all_odd_if_one_odd s_p P G); auto.
      apply BetH_diff23 in H6; auto. rewrite <- H7.
      apply H3. apply BetH_1_2 in H6; auto.    
Qed.

Corollary Cor2_Lemma2 : forall s_p O F F1 G1 (H: ~Incid_Poly O s_p), cross_poly O F s_p F -> 
  Ipsilateral_P F1 F O -> Ipsilateral_P G1 F O ->  BetH F1 F G1 ->
  (forall P, BetH F1 P F -> ~Incid_Poly P s_p) -> 
  (forall Q, BetH F Q G1 -> ~Incid_Poly Q s_p) ->
  ((forall P, BetH F1 P F -> in_poly P s_p) /\  
    (forall Q, BetH F Q G1 -> out_poly Q s_p)) \/  
  ((forall P, BetH F1 P F -> out_poly P s_p) /\  
    (forall Q, BetH F Q G1 -> in_poly Q s_p)).
Proof.
  intros. apply Cor1_Lemma2 in H4 as [].
  - left. split; auto.
     intros. split; auto. 
     pose proof H3.
     apply BetH_diff12 in H7.
     intros. pose proof (Theorem3 F1 F H7) as [P].
     apply H4 in H9. 
     assert
  - right. split; auto. admit.
Admitted.


Corollary Cor3_Lemma2 : forall s_p, (exists A, in_poly A s_p)
  /\ (exists B, out_poly B s_p).
Proof.
    intros. split.
Admitted.

(* 直线与多边形相交的次数 *)

Lemma exists_beth : forall l, exists A B C, 
  Incid A l /\ Incid B l /\ Incid C l /\ BetH A B C.
Proof.
  intros. pose proof (Incid_3_1 l) as [A [B[]]].
  pose proof (BetH_2 A B H) as [C].
  exists A, B, C. repeat split; try tauto.
  apply BetH_1_1 in H1 as [l0].
  assert(l = l0). { eapply line_eq in H; eauto; tauto. }
  subst. tauto.
Qed.

Lemma exists_beth_triple : forall l, 
  exists abc : Point * Point * Point, 
    let '(A, B, C) := abc in
    Incid A l /\ Incid B l /\ Incid C l /\ BetH A B C.
Proof.
  intros l.
  destruct (exists_beth l) as [A [B [C H]]].
  exists (A, B, C).
  exact H.
Qed.

Definition join_count_line_poly (l : Line) (s_p : s_poly_f) : nat :=
  let abc_sig := Cid (exists_beth_triple l) in  (* 提取元组 *)
  let '(A, B, C) := proj1_sig abc_sig in        (* 解包元组 *)
  (cross_count s_p B A) + (cross_count s_p B C).

Theorem Lemma3: forall l s_p, length (@p_fun s_p) = 3 -> 
  join_count_line_poly l s_p = 0 \/ join_count_line_poly l s_p = 2.
Proof.
  intros. 
Admitted.

Theorem Lemma4: forall P s_p, length (@p_fun s_p) = 3 -> 
  in_poly P s_p <-> forall m, m < 3 -> exists D, 
    BetH (cir_nth (m+1) (@p_fun s_p)) D (cir_nth (m+2) (@p_fun s_p)) /\
    BetH (cir_nth m (@p_fun s_p)) P D.
Proof.
  intros. split; intros.
  - admit.
  - admit. 
Admitted.

Definition Cevian A D s_p := length (@p_fun s_p) = 3 /\
  exists m, m < 3 /\ cir_nth m (@p_fun s_p) = A /\ 
  BetH (cir_nth (m+1) (@p_fun s_p)) D (cir_nth (m+2) (@p_fun s_p)).

  (* 先定义三角形构造函数 *)

Lemma p_len' : forall (A B D : Point), length [A;B;D] >= 3.
Proof. intros. auto. Qed.

 
Lemma p_Cof' : forall s_p m D, 
  BetH (cir_nth (m+1) (@p_fun s_p)) D (cir_nth (m+2) (@p_fun s_p)) -> 
  let A := cir_nth m (@p_fun s_p) in
  let B := cir_nth (m+1) (@p_fun s_p) in
  let C := cir_nth (m+2) (@p_fun s_p) in
  forall m, m < length [A;B;D] -> Incid_P_F (nth m [A;B;D] dP) (@p_f s_p).
Proof.
  intros. simpl in H0.
  assert(m0 = 0 \/ m0 = 1 \/ m0 = 2). lia.
  assert(Incid_P_F A (@p_f s_p) /\ Incid_P_F B (@p_f s_p) 
  /\ Incid_P_F C (@p_f s_p)) as [?[]].
  {pose proof (@p_len s_p). repeat split; apply (@p_Cof s_p); 
   apply Nat.mod_upper_bound; lia. }
  destruct H1 as [?|[?|?]]; subst; simpl; auto.
  pose proof H. apply BetH_1_2 in H.
  apply BetH_1_1 in H1. eapply (ColH_F B C); eauto.
  ColH_P.
Qed.



Lemma mod_neq_succ : forall m n, n > 1 -> (m + 1) mod n <> m mod n.
Proof.
  intros. rewrite <- Nat.add_mod_idemp_l.
Admitted.


Lemma p_noteq' : forall  s_p m D, 
  (* length (@p_fun s_p) = 3 -> *)
  BetH (cir_nth (m+1) (@p_fun s_p)) D (cir_nth (m+2) (@p_fun s_p)) -> 
  let A := cir_nth m (@p_fun s_p) in
  let B := cir_nth (m+1) (@p_fun s_p) in
  let C := cir_nth (m+2) (@p_fun s_p) in
  forall n m, n <> m -> n < length [A;B;D] -> m < length [A;B;D] ->
  nth n [A;B;D] dP <> nth m [A;B;D] dP.
Proof.
  intros. simpl in H1,H2.
  assert(m0 = 0 \/ m0 = 1 \/ m0 = 2). lia.
  assert(n = 0 \/ n = 1 \/ n = 2). lia.
  assert(B<>A). 
  { pose proof (@p_len s_p). apply (@p_noteq s_p);
    try (apply Nat.mod_upper_bound; lia).  
    apply mod_neq_succ. lia.
  }
  assert(A<>D). 
  { intro. subst. pose proof ((@p_notbet s_p)(m +1) m).
  replace (m+1+1) with (m+2) in H6. tauto. lia. }
  destruct H3 as [?|[?|?]]; destruct H4 as [?|[?|?]]; 
  subst; try tauto; simpl; auto; apply BetH_diff12 in H; auto.
Qed.


Lemma p_notbet' : forall s_p m D, 
  (* length (@p_fun s_p) = 3 -> *)
  BetH (cir_nth (m+1) (@p_fun s_p)) D (cir_nth (m+2) (@p_fun s_p)) -> 
  let A := cir_nth m (@p_fun s_p) in
  let B := cir_nth (m+1) (@p_fun s_p) in
  let C := cir_nth (m+2) (@p_fun s_p) in
  forall n m, 
   ~ BetH (cir_nth n [A;B;D]) (cir_nth m [A;B;D]) (cir_nth (n+1) [A;B;D]).
Proof.
  intros. unfold cir_nth.
  set (n mod length [A; B; D]) as n0.
  set (m0 mod length [A; B; D]) as m1.
  assert(n0 < 3 /\ m1 < 3). 
  { split; apply Nat.mod_upper_bound; lia. }
  assert(m1 = 0 \/ m1 = 1 \/ m1 = 2). lia.
  assert(n0 = 0 \/ n0 = 1 \/ n0 = 2). lia.
  destruct H1 as [? | [? | ?]]; destruct H2 as [? | [? | ?]];
  rewrite H1,H2. intro. apply BetH_diff12 in H3. tauto.
  assert(((n + 1) mod length [A; B; D]) = 2). 
  { rewrite <- Nat.add_mod_idemp_l. 
    replace (n mod length [A; B; D]) with 1. simpl. auto. 
    simpl. lia.
  }
  rewrite H3. simpl. 
Admitted.
  

Lemma p_notjoint' : forall s_p m D, 
  (* length (@p_fun s_p) = 3 -> *)
  BetH (cir_nth (m+1) (@p_fun s_p)) D (cir_nth (m+2) (@p_fun s_p)) -> 
  let A := cir_nth m (@p_fun s_p) in
  let B := cir_nth (m+1) (@p_fun s_p) in
  let C := cir_nth (m+2) (@p_fun s_p) in
  forall n m, 
   n < length [A; B; D] -> m < length [A; B; D] ->
               m <> n -> ~ (exists P,
                BetH (cir_nth n [A; B; D]) P (cir_nth (n+1) [A; B; D]) /\
                BetH (cir_nth m [A; B; D]) P (cir_nth (m+1) [A; B; D])).
Proof.
Admitted.
 

 
(* 先定义三角形构造函数 *)
Definition build_triangle_ABD (s_p : s_poly_f) m D 
  (H : BetH (cir_nth (m+1) (@p_fun s_p)) D (cir_nth (m+2) (@p_fun s_p))): s_poly_f := 
  let A := cir_nth m (@p_fun s_p) in
  let B := cir_nth (m+1) (@p_fun s_p) in
  let C := cir_nth (m+2) (@p_fun s_p) in
  Build_s_poly_f ([A;B;D]) (@p_f s_p) (p_len' A B D) 
  (p_Cof' s_p m D H) (p_noteq' s_p m D H) 
  (p_notbet' s_p m D H) (p_notjoint' s_p m D H).

  

Corollary Cor_Lemma4 : forall s_p m D P
  (H : BetH (cir_nth (m+1) (@p_fun s_p)) D (cir_nth (m+2) (@p_fun s_p))),
  in_poly P (build_triangle_ABD s_p m D H) -> 
  in_poly P s_p.
Proof.
  intros s_p A D P Hlen.
  (* 证明内容 *)
Admitted.



(* 射线OA和多边形s_p的第一个交点 *)

Definition first_on_poly s_p O A P := Ipsilateral_P P A O /\ Incid_Poly P s_p
  /\ forall Q, BetH O Q P -> ~ Incid_Poly Q s_p.

(* 如果存在交点，那么在射线OA上存在最靠近O的交点 *)
Lemma exists_first_on : forall s_p O A (H: ~ Incid_Poly O s_p), 
  (exists P, Ipsilateral_P P A O /\ Incid_Poly P s_p) ->
  exists P, first_on_poly s_p O A P.
Proof.
  intros. pose proof (join_s_p_points O A s_p H) as L.
  pose proof (T6_apply s_p O A H) as [L'].
  exists (nth 0 L' dP).
  split. admit. 
  split. admit.
Admitted.

Lemma Ipsilateral_P_B: forall A B C, 
  B<>C -> Ipsilateral_P B C A -> 
  BetH B C A \/ BetH C B A.
Proof.
  intros. apply Ipsilateral_P_SA in H0; tauto.
Qed.

Theorem Lemma5_1: forall s_p A B, A <> B -> in_poly A s_p ->
  (forall P, BetH A P B -> ~ Incid_Poly P s_p) -> 
  (forall P, BetH A P B -> in_poly P s_p) /\ 
  (Incid_Poly B s_p \/ in_poly B s_p).
Proof.
  intros.
  destruct (classic (exists P, Ipsilateral_P P A B /\ Incid_Poly P s_p));
  destruct (classic (exists P, Ipsilateral_P P B A /\ Incid_Poly P s_p)).
  - 

      apply exists_first_on in H3;
      try (destruct H0; tauto).
     







      destruct H2 as [M[]]. destruct H3 as [N[]].
    destruct H4,H5.
    assert(BetH M A B).
    { apply Ipsilateral_P_B in H2 as []; auto.
      apply H1 in H2. tauto. intro. subst. destruct H0. tauto. 
    }
    destruct (classic (B=N)).
    + subst. 
      assert(M<>N). { red in H2. tauto. }
      apply Cor1_Lemma2 in H6 as []; auto; split; auto; intros. 
      * apply H6. apply BetH_1_3 in H8,H10.
        pose proof (lem2_T5 N P A M H10 H8). tauto.
      * apply BetH_1_3,H6 in H8.
        apply in_not_out in H0. tauto.
    + assert(BetH A B N).
      { apply Ipsilateral_P_B in H3 as []; auto;
        apply BetH_1_3 in H3; auto.
        apply H1 in H3. tauto. 
      }
      assert(BetH M B N /\ BetH M A N) as []. { apply lem1_T5; auto. }
      assert(forall P, BetH M P N -> ~ Incid_Poly P s_p).
      { intros. intro. admit.  }
      assert(M<>N). { apply BetH_1_2 in H11. auto. }
      apply Cor1_Lemma2 in H13 as []; auto.
      * split. intros. apply H13. 
        apply (five_points_beth M A B N); auto.
        right. apply H13; auto.
      * apply H13 in H12. apply in_not_out in H0. tauto.
  - admit.
  - admit.
Admitted.



Theorem Lemma5_2: forall s_p A B, A <> B -> out_poly A s_p ->
  (forall P, BetH A P B -> ~ Incid_Poly P s_p) -> 
  (forall P, BetH A P B -> out_poly P s_p) /\ 
  (Incid_Poly B s_p \/ out_poly B s_p).
Proof.
Admitted.


Theorem Lemma6_1 : forall s_p (segs : seg_group), 
  let A := (nth 0 (@s_list segs) dP) in
  in_poly A s_p 
  -> (forall m, m < length (@s_list segs) - 1 
    -> (~ Incid_Poly (nth m (@s_list segs) dP) s_p 
    /\ (forall P, BetH (nth m (@s_list segs) dP) P (nth (m+1) (@s_list segs) dP) 
    -> ~ Incid_Poly P s_p)))
  -> forall m, m < length (@s_list segs) - 1 
    -> ( in_poly (nth m (@s_list segs) dP) s_p 
    /\ (forall P, BetH (nth m (@s_list segs) dP) P (nth (m+1) (@s_list segs) dP) 
    -> in_poly P s_p)) .
Proof.
  intros. set (s_list := @s_list segs) in *.
  assert (forall k, k < (length s_list) - 1 -> in_poly (nth k s_list dP) s_p).
  { intros. induction k; auto.
    set (M := nth k s_list dP).
    set (N:= nth (k + 1) s_list dP).
    assert(k < length s_list - 1). lia.
    assert(M<>N). { apply ((@s_diff segs) k); auto. }
    pose proof H3. apply IHk in H3.
    pose proof (H0 k H5) as []. 
    pose proof (Lemma5_1 s_p M N H4 H3 H7) as [].
    assert(S k = k + 1). {  rewrite Nat.add_comm. simpl. auto. }
    rewrite H10 in *.
    destruct H9. pose proof (H0 (k + 1) H2) as [].
    tauto. apply H9.
  }
  split. apply H2; auto. 
  apply Lemma5_1. apply (@s_diff segs); auto.
  apply H2; auto. apply H0; auto.
Qed.

Theorem Lemma6_2 : forall s_p (segs : seg_group), 
  let A := (nth 0 (@s_list segs) dP) in
  out_poly A s_p 
  -> (forall m, m < length (@s_list segs) - 1 
    -> (~ Incid_Poly (nth m (@s_list segs) dP) s_p 
    /\ (forall P, BetH (nth m (@s_list segs) dP) P (nth (m+1) (@s_list segs) dP) 
    -> ~ Incid_Poly P s_p)))
  -> forall m, m < length (@s_list segs) - 1 
    -> ( out_poly (nth m (@s_list segs) dP) s_p 
    /\ (forall P, BetH (nth m (@s_list segs) dP) P (nth (m+1) (@s_list segs) dP) 
    -> out_poly P s_p)) .
Proof.
  intros. set (s_list := @s_list segs) in *.
  assert (forall k, k < (length s_list) - 1 -> out_poly (nth k s_list dP) s_p).
  { intros. induction k; auto.
    set (M := nth k s_list dP).
    set (N:= nth (k + 1) s_list dP).
    assert(k < length s_list - 1). lia.
    assert(M<>N). { apply ((@s_diff segs) k); auto. }
    pose proof H3. apply IHk in H3.
    pose proof (H0 k H5) as []. 
    pose proof (Lemma5_2 s_p M N H4 H3 H7) as [].
    assert(S k = k + 1). {  rewrite Nat.add_comm. simpl. auto. }
    rewrite H10 in *.
    destruct H9. pose proof (H0 (k + 1) H2) as [].
    tauto. apply H9.
  }
  split. apply H2; auto. 
  apply Lemma5_2. apply (@s_diff segs); auto.
  apply H2; auto. apply H0; auto.
Qed.

(* Theorem Lemma7 : forall  *)

Theorem Lemma9 : forall s_p m A B C, 
  let P := cir_nth m (@p_fun s_p) in
  let Q := cir_nth (m+1) (@p_fun s_p) in
  BetH P C Q -> in_poly A s_p -> in_poly B s_p ->
  (forall D, BetH A D C -> ~ Incid_Poly D s_p) ->
  (forall D, BetH B D C -> ~ Incid_Poly D s_p) ->
  Ipsilateral_S P Q A B.
Proof.
  intros.    
Admitted.

  




  
    



(* ========== Jordan定理的主要结论 ========== *)


(* 定理9.1：两个内点可用不经过多边形的折线连接 *)
Theorem Theorem9_1 : forall s_p A B, 
  A <> B -> 
  in_poly A s_p ->
  in_poly B s_p -> 
  exists L : list Point, 
    length L >= 2 /\
    (forall i, i < length L -> 
      Incid_P_F (nth i L dP) (@p_f s_p) /\ 
      ~ Incid_Poly (nth i L dP) s_p) /\ 
    nth 0 L dP = A /\ 
    nth (length L - 1) L dP = B /\ 
    (forall m, m < length L - 1 -> 
      nth m L dP <> nth (m + 1) L dP).
Proof.
  intros s_p A B Hdiff HA HB.
  (* 构造连接A和B的折线 *)
  (* 关键思想：在平面内找一条避开多边形的路径 *)
  admit.
Admitted.

(* 定理9.2：两个外点可用不经过多边形的折线连接 *)
Theorem Theorem9_2 : forall s_p A B, 
  A <> B -> 
  out_poly A s_p ->
  out_poly B s_p -> 
  exists L : list Point,
    length L >= 2 /\
    (forall i, i < length L -> 
      Incid_P_F (nth i L dP) (@p_f s_p) /\ 
      ~ Incid_Poly (nth i L dP) s_p) /\ 
    nth 0 L dP = A /\ 
    nth (length L - 1) L dP = B /\ 
    (forall m, m < length L - 1 -> 
      nth m L dP <> nth (m + 1) L dP).
Proof.
  intros s_p A B Hdiff HA HB.
  admit.
Admitted.

(* 定理9.3：如果直线上有内点，则必有外点 *)
Theorem Theorem9_3 : forall l A s_p, 
  Incid A l -> 
  Incid_L_F l (@p_f s_p) ->
  in_poly A s_p ->
  exists B, Incid B l /\ out_poly B s_p.
Proof.
  intros l A s_p HA Hlf HAin.
  (* 在直线l上，从A出发足够远的点必定是外点 *)
 
  (* 从A沿着直线l移动，最终会到达外部 *)
  admit.
Admitted.

(* 定理9.4：存在完全在外域中的直线 *)
Theorem Theorem9_4 : forall s_p, 
  exists l, 
    Incid_L_F l (@p_f s_p) /\
    forall A, Incid A l -> out_poly A s_p.
Proof.
  intro s_p.
  (* 在平面上选择一条离多边形足够远的直线 *)
  (* 这条直线上的所有点都是外点 *)
  admit.
Admitted.

(* ========== Jordan定理的完整陈述 ========== *)

Theorem Jordan_Curve_Theorem : forall s_p : s_poly_f,
  (* 1. 内点和外点覆盖平面（除多边形外） *)
  (forall P, Incid_P_F P (@p_f s_p) ->
    in_poly P s_p \/ out_poly P s_p \/ Incid_Poly P s_p) /\
  (* 2. 内点与外点的连线必经过多边形 *)
  (forall A B, in_poly A s_p -> out_poly B s_p ->
    forall L, 
      (length L >= 2) ->
      nth 0 L dP = A ->
      nth (length L - 1) L dP = B ->
      (forall m, m < length L - 1 -> 
        nth m L dP <> nth (m + 1) L dP) ->
      exists m, m < length L /\ 
        Incid_Poly (nth m L dP) s_p) /\
  (* 3. 两个内点可用不经过多边形的路径连接 *)
  (forall A B, in_poly A s_p -> in_poly B s_p ->
    exists L,
      nth 0 L dP = A /\
      nth (length L - 1) L dP = B /\
      (forall m, m < length L -> ~ Incid_Poly (nth m L dP) s_p)) /\
  (* 4. 两个外点可用不经过多边形的路径连接 *)
  (forall A B, out_poly A s_p -> out_poly B s_p ->
    exists L,
      nth 0 L dP = A /\
      nth (length L - 1) L dP = B /\
      (forall m, m < length L -> ~ Incid_Poly (nth m L dP) s_p)) /\
  (* 5. 存在完全在外域的直线 *)
  (exists l, forall P, Incid P l -> out_poly P s_p) /\
  (* 6. 不存在完全在内域的直线 *)
  (forall l, ~ (forall P, Incid P l -> in_poly P s_p)).
Proof.
  intro s_p.
  repeat split.
  - (* 覆盖性 *) admit.
  - (* 内外点连线必过多边形 *) admit.
  - (* 内点连接 *) admit.
  - (* 外点连接 *) admit.
  - (* 外域直线存在 *) admit.
  - (* 内域直线不存在 *) admit.
Admitted.





