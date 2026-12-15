import Rule30.DoubleRelayRulerWire

/-!
Each master tape supports many overlapping executions of one
two-counter program. At any even height the X-zero selector is a
literal bit. Changing this bit reverses all later restart outcomes,
including the common all-time stationary detector.
-/
namespace Rule30.Two.RelayRuler
open RelayBits (Stage gap slots up span parity result branch Prefix checkpoint change lane)
open Choice (center distance)
open Choice.Index (tag)
open RelayTrack (Matches)
open Feedback.Wall

def fork (x y w : Nat) (g e : Bool) :=
  change (rowAt x y g (2*w)) (2*w) (padding x y) e

theorem isolated (x y w : Nat) (g : Bool) (i : Int) :
    fork x y w g true i≠fork x y w g false i ↔ i=center (2*w) (padding x y)+72 :=
  RelayBits.isolated _ _ _ _

theorem decisive (x y w : Nat) (g e : Bool) (p : 0<w) (h : w≤gap x y)
    {b : Nat} (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let a := fork x y w g e
    let c := center (2*w) (padding x y)
    let f := lane x y g w
    currentAs a b w=some (branch w f) ∧ a (c+72)=(f ^^ e) ∧ a (c+74)=f ∧
    (∀ d j, Prefix d j → j<w →
      let z := run a (1040*(2*w-2*j))
      let r := lane x y g j ^^ e
      let c' := center (2*j) (padding x y)
      currentAs z b d=some (branch j r) ∧ View (branch j r) z ∧ z (c'+72)=r ∧ z (c'+74)=r) ∧
    (∀ t, detector.fires (run a t) ↔ 4+t=Choice.time (2*w) (padding x y) ∧
      (result x y g ^^ e)=false) := by
  have v := stream x y g (by omega) (2*w) (by omega)
  have m : Matches mask (up x y) (up y x) g (1040*(slots x y-2*w)+4) (fork x y w g e) := by
    have z : Matches mask (up x y) (up y x) g (1040*(slots x y-2*w)) (rowAt x y g (2*w)) :=
      fun _ _ => rfl
    have r := z.advance 4
    cases e
    · exact r
    apply r.changed
    change center (2*w) (padding x y)+72<6*↑(distance (slots x y) (padding x y))+99+
      ↑(1040*(slots x y-2*w)+4:Nat)
    unfold center distance
    rw [RelayBits.upper,span];omega
  have l : 2*w≤slots x y := by rw [RelayBits.upper,span];omega
  have a := v.check p e
  have k := v.after p e
  dsimp only
  rw [asLocated m (by decide) (by omega) (by omega),show slots x y-(slots x y-2*w)=2*w by omega]
  refine ⟨a.1,a.2.1,a.2.2,?_,k.2⟩
  intro d j q lt
  have r := q.bounds
  have z := k.1 j lt
  have t := z.test r.1
  have c := z.inspect (w:=d) (by omega) (by omega) (t:=4) (by omega) (by omega)
  dsimp only at c t ⊢
  have count : 1040*(2*w-2*j)-4+4=1040*(2*w-2*j) := by omega
  have bit : (result x y g ^^ e ^^ parity j)=(lane x y g j ^^ e) := switch _ _ _
  rw [begins q,Stage.entry_group _ r.1,RelayBits.entry_test _ r.1,← run_add,count,bit] at c
  have y0 := t.2
  rw [← run_add,count,bit] at y0
  have f := m.advance (1040*(2*w-2*j))
  rw [show 1040*(slots x y-2*w)+4+1040*(2*w-2*j)=1040*(slots x y-2*j)+4 by omega] at f
  rw [asLocated f (by decide) (by omega) (by omega),show slots x y-(slots x y-2*j)=2*j by omega]
  exact ⟨c,y0⟩

/-- All source visits on the originally programmed input use this
same interpretation. The restart readout is optional. -/
theorem repeated (x y w : Nat) (g : Bool) (q : Prefix (gap x y) w)
    {b : Nat} (hb : tag (extent x y)+↑(1040*slots x y+8:Nat)≤b) :
    let z := visit x y g w
    let f := lane x y g w
    let c := center (2*w) (padding x y)
    current z b=some (branch w f) ∧ View (branch w f) z ∧ z (c+72)=f ∧ z (c+74)=f := by
  have p := q.bounds
  have h := ordinary x y g (by omega) (n:=2*w) (by omega) (t:=4) (by omega) (by omega) hb
  dsimp only at h
  rw [begins q,Stage.entry_group _ p.1,RelayBits.entry_test _ p.1] at h
  exact ⟨h,(shared x y g (Nat.le_refl _) q hb).2⟩

end Rule30.Two.RelayRuler
