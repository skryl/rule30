import Rule30.DoubleRelayBitsLanguage

/-!
At a launch with a nonempty tape the +72 site can be changed
independently of the +74 site. The latter gives the occupied side.
The former controls the occupied side in later binary rounds.
-/
namespace Rule30.Two.RelayBits
open Recurrent Feedback.Wall
open Choice (board center distance bound returned)
open Choice.Index (tag)
open Ferry (level probe readJob)
open RelayScale (flip flip_resume)

variable {r : Row} {n d s k pad : Nat} {a : Stage} {g : Bool}

private theorem tail (z : Row) (n d : Nat) (b : Bool) :
    level (run z 1) (center (n+1) d) 5 b =
      if Ferry.probe (run z 1) (center (n+1) d) 5 b 0 then
        1+level (run z 1036) (center n d) 0 b else 0 := by
  have l : bound (center (n+1) d)=bound (center n d)+1 := by
    unfold bound center distance;omega
  have h : (fun i => Ferry.probe (run z 1) (center (n+1) d) 5 b (i+1))=
      Ferry.probe (run z 1036) (center n d) 0 b := by
    funext i
    rw [Ferry.probe,Ferry.probe,if_neg (by omega),if_neg (by omega),← run_add,← run_add,
      show 1+(1040*(i+1)-5)=1036+(1040*i-0) by omega,
      show center (n+1) d-480*↑(i+1:Nat)=center n d-480*i by unfold center distance;omega]
  rw [level,l,Feedback.count,h]
  rfl

theorem Ready.unchanged (v : Ready r (n+1) d a g pad) (e b : Bool) :
    level (run (flip r n pad e) 1) (center (n+1) pad) 5 b =
      level (run (flip r n pad false) 1) (center (n+1) pad) 5 b := by
  let c := center (n+1) pad
  have p (j : Int) (t : j<c) :
      run (flip r n pad e) 1 j=run (flip r n pad false) 1 j := by
    apply light_cone
    intro i _ h
    cases e
    · rfl
    exact Decidable.byContradiction (fun u => by
      have := (RelayScale.single r n pad i).mp u
      unfold c at t;omega)
  have h : Ferry.probe (run (flip r n pad e) 1) c 5 b 0=
      Ferry.probe (run (flip r n pad false) 1) c 5 b 0 := by
    simp only [Ferry.probe, true_and, if_true, p (c-9) (by omega), p (c-7) (by omega)]
  unfold c at h
  rw [tail,tail,h,flip_resume,flip_resume]
  have f (w : Bool) := (v.feedback w false).tape.level 0 (Or.inl rfl) b
  simp only [run] at f
  rw [f,f]

theorem Ready.wires (v : Ready r (n+1) d a g pad) (e : Bool) :
    let z := flip r n pad e
    let c := center (n+1) pad
    z (c+72)=(g ^^ e) ∧ z (c+74)=g := by
  obtain ⟨p,q⟩ := v.tape.at4
  cases e <;> simp [RelayScale.flip,toggle,p,q]

theorem Ready.check (v : Ready r (n+1) d a g pad)
    (l : Ferry.Valid s k (a.raw d)) (e : Bool) :
    inspect (flip r n pad e) (center (n+1) pad) s k 4=checkpoint a g 4 := by
  have h : present (run (flip r n pad e) 1) (center (n+1) pad) s k 5=a := by
    have q : readJob (run (flip r n pad e) 1) (center (n+1) pad) 5 s k=
        readJob (run (flip r n pad false) 1) (center (n+1) pad) 5 s k := by
      rw [readJob,readJob,v.unchanged e false,v.unchanged e true]
    rw [present,q,RelayScale.flip,if_neg (by decide),← run_add]
    exact v.here l 5 (Or.inr rfl)
  simp [inspect,h,(v.wires e).2]

theorem Ready.quiet (v : Ready r (n+1) d a g pad) (e : Bool) (t : Nat) (l : t<1036) :
    ¬detector.fires (run (flip r n pad e) t) := by
  intro hit
  apply v.tape.early (t:=4+t) (by omega)
  rw [run_add]
  intro i
  have h : detector.start+i.val≤72 := by
    have u := i.isLt
    change i.val<(List.ofFn (fun j : Fin 137 => pattern.testBit j.val)).length at u
    rw [List.length_ofFn] at u
    change -64+(i.val:Int)≤72;omega
  have p : 1040≤center (n+1) pad := by
    have q := v.tape.space.room
    rw [RelayTrack.size] at q
    unfold center distance;omega
  refine Eq.trans ?_ (hit i)
  apply light_cone
  intro j _ hi
  cases e
  · rfl
  simp only [RelayScale.flip,if_true,toggle,if_neg (show j≠center (n+1) pad+72 by omega)]

def change (z : Row) (n pad : Nat) (e : Bool) :=
  if e then toggle (run z 4) (center n pad+72) else run z 4

theorem isolated (z : Row) (n pad : Nat) (i : Int) :
    change z n pad true i≠change z n pad false i ↔ i=center n pad+72 :=
  toggle_one _ _ _

variable {x y b : Nat} {u : Bool} {z : Row}

theorem Live.respond (o : Live x y g a u z) (e : Bool) (l : 0<a.left)
    (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let p := u ^^ parity a.magnitude
    let w := change z a.left (padding x y) e
    let c := center a.left (padding x y)
    current w b=checkpoint a p 4 ∧ w (c+72)=(p ^^ e) ∧ w (c+74)=p ∧
    Live x y g a.next (u ^^ e) (run w 1036) ∧
    (∀ t, detector.fires (run w t) ↔ 4+t=Choice.time a.left (padding x y) ∧ (u ^^ e)=false) := by
  have h := Stage.lower a l
  have k := o.limit
  have m : RelayTrack.Matches Stage.mask (up x y) (up y x) g (1040*pass x y a+4)
      (change z a.left (padding x y) e) := by
    have r := o.matched.advance 4
    cases e
    · exact r
    apply r.changed
    change center a.left (padding x y)+72<6*↑(distance (slots x y) (padding x y))+99+
      ↑(1040*pass x y a+4:Nat)
    unfold center distance;omega
  have next : Live x y g a.next (u ^^ e) (run (change z a.left (padding x y) e) 1036) := by
    have r := m.advance 1036
    rw [show 1040*pass x y a+4+1036=1040*pass x y a.next by unfold pass;omega] at r
    refine ⟨o.later.next,r,?_⟩
    obtain ⟨r0,v,rfl⟩ := o.physical
    rw [h] at v ⊢
    have w := v.feedback e false
    have q := Stage.final_next a (u ^^ parity a.magnitude ^^ e) l
    rw [o.later.inverted,o.later.final] at q
    rw [Bool.xor_false,o.later.next.recover _ _ q] at w
    exact ⟨_,w,flip_resume _ _ _ _⟩
  have size := (found o.valid o.later).2.1
  dsimp only
  rw [observed m (by decide) (by omega) (by omega),size]
  refine ⟨?_,?_,?_,next,?_⟩
  · obtain ⟨r,v,rfl⟩ := o.physical;rw [h] at v ⊢;exact v.check o.credit e
  · obtain ⟨r,v,rfl⟩ := o.physical;rw [h] at v ⊢;exact (v.wires e).1
  · obtain ⟨r,v,rfl⟩ := o.physical;rw [h] at v ⊢;exact (v.wires e).2
  intro t
  by_cases p : t<1036
  · obtain ⟨r,v,rfl⟩ := o.physical
    rw [h] at v ⊢
    exact iff_of_false (v.quiet e t p) (by rw [Choice.later];omega)
  rw [show t=1036+(t-1036) by omega,run_add,next.alarm,h,Choice.later]
  exact and_congr (by omega) Iff.rfl

end Rule30.Two.RelayBits
