import Rule30.TrackGraftInterrupt

/-! The same causal tests hold on the mounted array. Its
distinguished lane carries a real high bit of each successive
record. Cutting any one of them prevents all later reports. -/
namespace Rule30.TrackGraft
open TrackBrake (clock stop watch cut phase)
set_option Elab.async false

variable {d i k j : Nat} {p : Pair}

theorem Group.regions (g : Group d) (e : g.pairs[i]?=some p) :
    let x := g.plane
    let a := place (d+1) i
    let t := endTime d
    TrackBrake.Zone x (a p.1.toNat) t true 0 ∧
    TrackBrake.Zone x (a 2) t (!p.2) (width (d+1) i) ∧
    Window x (a 3) t p.2 := by
  have r := locations (d+1) e
  have a : TrackBrake.Zone (load (d+1) g.pairs) (place (d+1) i p.1.toNat) (endTime d) true 0 := by
    cases q : p.1
    · have p₀ := r.1;rw [q] at p₀;exact p₀
    have p₁ := r.2.1;rw [q] at p₁;exact p₁
  rw [plane,material]
  refine ⟨?_,?_,?_⟩ <;> intro n l u <;>
    rw [intact _ _ _ (by unfold place;unfold endTime at l;omega)]
  · exact a _ l u
  · exact r.2.2.1 _ l u
  exact r.2.2.2.1 _ l u

theorem Group.repeat (g : Group d) (e : g.pairs[i]?=some p) (b : p.2=true) (l : k≤d+1) :
    let x := g.plane
    let z := place (d+1) i 3
    let t := clock (2*k)
    let a := t+84
    let n := t+168
    spot x z t 0=true ∧ spot x z a 0=true ∧ spot x z a 3=true ∧
    spot x z n 0=true ∧ spot x z n 46=true ∧
    test x z t 0 0=false ∧ test x z t 0 3=false ∧
    test x z a 0 0=false ∧ test x z a 3 46=false ∧
    (0<k → spot x z t 46=true ∧ spot x z a 138=true ∧ test x z t 46 138=false) := by
  have h := (g.regions e).2.2
  rw [b] at h
  exact h.feed (k:=k) (by unfold endTime stop clock;omega)

theorem Group.portal (g : Group d) :
    Portal (install.row (unpack g.pairs)) d (!g.bit) := by
  rw [material]
  have u : last d<2^d := by unfold last;have := Nat.two_pow_pos d;omega
  exact installed (g.at_index u)

theorem Group.contact (g : Group d) (j : Nat) :
    let t := clock j
    let y := phase j
    let w := read g.plane (d+1) t (last d) y 3
    w[front y 3]?=some (run (install.row (unpack g.pairs)) t (pin d j)) := by
  have l (y : Bool) : front y 3<size y 3 := by cases y <;> decide
  dsimp only
  rw [read,pads,List.getElem?_map,List.getElem?_map,List.getElem?_eq_getElem (by rw [List.length_range];exact l _),
      List.getElem_range]
  dsimp only [Option.map]
  rw [port,if_pos rfl,lead,sample,spot,plane,read_raw,edge]
  dsimp only
  apply congrArg some
  apply congrArg (run _ _)
  unfold pin;omega

theorem Group.cut (g : Group d) (b : g.bit=false) (l : j≤2*d+3) :
    let x := install.row (unpack g.pairs)
    let y := interrupt x d j
    run x (clock j) (pin d j)=true ∧
    (∀m,j+m≤2*d+3 → run x (clock (j+m)) (pin d (j+m))=true ∧
        run y (84*m) (pin d (j+m))=false) ∧
    alarm.fires (run x (endTime d)) ∧ (∀s,¬alarm.fires (run y s)) := by
  have h := g.portal
  rw [b,Bool.not_false] at h
  have u : clock j≤leadTime d := by unfold leadTime TrackBrake.release clock;omega
  exact ⟨h.high u,fun _ r => h.remaining (by unfold leadTime TrackBrake.release clock;omega),
    (h.criterion _).mpr ⟨rfl,rfl⟩,h.no_report u⟩

end Rule30.TrackGraft
