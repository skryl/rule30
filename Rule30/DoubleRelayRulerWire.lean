import Rule30.DoubleRelayRulerRestart

/-!
A one-site selector flip preserves the two local amounts and the
shared instruction, then reverses every smaller restart, including
ones outside the originally chosen list of binary prefixes.
-/
namespace Rule30.Two.RelayRuler
open RelayBits (Stage gap slots up span parity result branch Prefix checkpoint pass change lane)
open Choice (board center distance bound)
open Choice.Index (tag)
open RelayTrack (Matches)
open RelayScale (flip flip_resume)
open Feedback.Wall
open Recurrent (toggle)

variable {z : Row} {x y n w d k b : Nat} {g u : Bool}

theorem asLocated {t : Nat} (a : Matches mask (up x y) (up y x) g (1040*k+t) z)
    (l : t<1040) (ht : 1040*k+t≤1040*slots x y+8)
    (hb : tag (extent x y)+↑(1040*k+t:Nat)≤b) (w : Nat) :
    currentAs z b w=inspectAs z (center (slots x y-k) (padding x y)) w t := by
  rw [currentAs,a.recover ht hb]
  dsimp only
  rw [show (1040*k+t)/1040=k by omega,show (1040*k+t)%1040=t by omega]
  change inspectAs z (6*↑(extent x y)-480*↑k) _ _=_
  rw [show (6:Int)*↑(extent x y)-480*↑k=center (slots x y-k) (padding x y) by
      change (6:Int)*↑(distance (slots x y) (padding x y))-480*↑k=_
      unfold center distance;omega]

private theorem tail (z : Row) (n d : Nat) (b : Bool) :
    Ferry.level (run z 1) (center (n+1) d) 5 b =
      if Ferry.probe (run z 1) (center (n+1) d) 5 b 0 then
        1+Ferry.level (run z 1036) (center n d) 0 b else 0 := by
  have l : bound (center (n+1) d)=bound (center n d)+1 := by
    unfold bound center distance;omega
  have h : (fun i => Ferry.probe (run z 1) (center (n+1) d) 5 b (i+1))=
      Ferry.probe (run z 1036) (center n d) 0 b := by
    funext i
    rw [Ferry.probe,Ferry.probe,if_neg (by omega),if_neg (by omega),← run_add,← run_add,
      show 1+(1040*(i+1)-5)=1036+(1040*i-0) by omega,
      show center (n+1) d-480*↑(i+1:Nat)=center n d-480*i by unfold center distance;omega]
  rw [Ferry.level,l,Feedback.count,h]
  rfl

theorem unchanged {r : Row} (v : RelayTrack.Ready mask r (n+1) (.send (n+1) (n+1)) g d) (e b : Bool) :
    Ferry.level (run (flip r n d e) 1) (center (n+1) d) 5 b =
      Ferry.level (run (flip r n d false) 1) (center (n+1) d) 5 b := by
  let c := center (n+1) d
  have p (j : Int) (t : j<c) :
      run (flip r n d e) 1 j=run (flip r n d false) 1 j := by
    apply light_cone
    intro i _ h
    cases e
    · rfl
    exact Decidable.byContradiction (fun u => by
      have := (RelayScale.single r n d i).mp u
      unfold c at t;omega)
  have h : Ferry.probe (run (flip r n d e) 1) c 5 b 0=
      Ferry.probe (run (flip r n d false) 1) c 5 b 0 := by
    simp only [Ferry.probe, true_and, if_true, p (c-9) (by omega), p (c-7) (by omega)]
  unfold c at h
  rw [tail,tail,h,flip_resume,flip_resume]
  have f (w : Bool) := (v.feedback w false).level 0 (Or.inl rfl) b
  simp only [run] at f
  rw [f,f]

theorem quiet {r : Row} (v : RelayTrack.Ready mask r (n+1) (.send (n+1) (n+1)) g d) (e : Bool) (t : Nat) (l : t<1036) :
    ¬detector.fires (run (flip r n d e) t) := by
  intro hit
  apply v.early (t:=4+t) (by omega)
  rw [run_add]
  intro i
  have h : detector.start+i.val≤72 := by
    have u := i.isLt
    change i.val<(List.ofFn (fun j : Fin 137 => pattern.testBit j.val)).length at u
    rw [List.length_ofFn] at u
    change -64+(i.val:Int)≤72;omega
  have p : 1040≤center (n+1) d := by
    have q := v.space.room
    rw [RelayTrack.size] at q
    unfold center distance;omega
  refine Eq.trans ?_ (hit i)
  apply light_cone
  intro j _ hi
  cases e
  · rfl
  simp only [RelayScale.flip,if_true,toggle,if_neg (show j≠center (n+1) d+72 by omega)]

theorem Stream.level (v : Stream (n+1) d u z) (e b : Bool) :
    Ferry.level (run (change z (n+1) d e) 1) (center (n+1) d) 5 b=n+1 := by
  obtain ⟨r,a,rfl⟩ := v
  have h := unchanged a e b
  rw [show flip r n d false=run (board r (n+1) d) 4 by rfl,← run_add,
    a.level 5 (by decide)] at h
  exact h

theorem Stream.check (v : Stream (2*w) d u z) (p : 0<w) (e : Bool) :
    let r := change z (2*w) d e
    let c := center (2*w) d
    let f := u ^^ parity w
    inspectAs r c w 4=some (branch w f) ∧ r (c+72)=(f ^^ e) ∧ r (c+74)=f := by
  dsimp only
  have z0 := (v.test p).2.2
  have wires :
      change z (2*w) d e (center (2*w) d+72)=(u ^^ parity w ^^ e) ∧
      change z (2*w) d e (center (2*w) d+74)=(u ^^ parity w) := by
    cases e <;> simp [change,toggle,z0]
  refine ⟨?_,wires⟩
  have h (b : Bool) :
      Ferry.level (run (change z (2*w) d e) 1) (center (2*w) d) 5 b=2*w := by
    generalize eq : 2*w=k at v ⊢
    cases k
    · omega
    exact v.level _ _
  have a : RelayBits.present (run (change z (2*w) d e) 1) (center (2*w) d) (3*w) (3*w-2*w) 5=
      Stage.entry w := by
    rw [RelayBits.present,Ferry.readJob,h,h]
    have b := (Stage.entry_later w).raw w
    rw [Stage.entry_size _ p,span] at b
    rw [Ferry.identify,if_neg (by omega),show 2*(3*w-2*w)+max (2*w) (2*w)-3*w=3*w-2*w by omega,
        show max (2*w) (2*w)=2*w by omega,← b,Stage.recover (Stage.entry_valid (.first p))]
  simp only [inspectAs,RelayRuler.height,show (4:Nat)≤5 by decide,if_true,show (5:Nat)-4=1 by decide,h,
    RelayRuler.inspect,show (4:Nat)≠0 by decide,if_false,a,wires.2,entry _ p,Bool.xor_false,
    RelayBits.entry_test _ p]

theorem Stream.after (v : Stream (2*w) d u z) (p : 0<w) (e : Bool) :
    let r := change z (2*w) d e
    (∀ j<w, Stream (2*j) d (u ^^ e) (run r (1040*(2*w-2*j)-4))) ∧
    (∀ t, detector.fires (run r t) ↔ 4+t=Choice.time (2*w) d ∧ (u ^^ e)=false) := by
  generalize h : 2*w=k at v ⊢
  cases k with
  | zero => omega
  | succ k =>
    have f := v.respond e
    constructor
    · intro j l
      have a := f.later (2*j) (by omega)
      rw [← run_add,show 1036+1040*(k-2*j)=1040*(k+1-2*j)-4 by omega] at a
      exact a
    intro t
    by_cases b : t<1036
    · obtain ⟨r,a,rfl⟩ := v
      exact iff_of_false (quiet a e t b) (by rw [Choice.later];omega)
    dsimp only
    rw [show t=1036+(t-1036) by omega,run_add,f.alarm,Choice.later]
    exact and_congr (by omega) Iff.rfl

end Rule30.Two.RelayRuler
