import Rule30.DoubleLiveCycleRelayEdit

/-! Activation and the recurring zero tests on the single-1 input. -/
namespace Rule30.Two.LiveCycle.Relay
open Ruler (frame)
open Double.Live (detector)

def window (i j t : Nat) := view (run (install i j) t) (origin (i+j)+↑t)
def activation (i j : Nat) :=
  delay i j+waitFor (i+j) (window i j (delay i j))

theorem window_add (i j t u : Nat) :
    window i j (t+u)=frame (window i j t) u := by
  rw [window,run_add,Int.natCast_add,←Int.add_assoc,translate];rfl

theorem decision (i j : Nat) :
    let x := run (install i j) (delay i j)
    (enabled x ↔ (i+j)%2=1) ∧ ((detector false).fires x ↔ ¬enabled x) := by
  have f : Front ⟨.back (Transfer.odd (i+j)),i+j,0⟩
      (run (install i j) (64*Transfer.last i j+2)) := by
    apply Front.carry (incoming i j) (Transfer.initial i j)
    have g := Transfer.Rel.back i j (i+j) (Nat.le_refl _)
    rw [Nat.sub_self,Transfer.launch,←run_add] at g
    exact g
  have e := f.advance (by simp) (by simp [early,entry,stopped,program])
  have a : (Transfer.cue (run (install i j) (64*Transfer.last i j+2))).2=57 := by
    rw [Transfer.cue,f.label]
    have m : run (install i j) (64*Transfer.last i j+2) (-121)=
        (Transfer.odd (i+j) ^^ decide (0<0)) := f.test
    rw [m]
    cases Transfer.odd (i+j) <;> rfl
  have g := e.2.1.label
  rw [a,←run_add,show 64*Transfer.last i j+2+57=delay i j by unfold delay;omega] at g
  dsimp only
  rw [fires,enabled,g]
  simp [step,Transfer.program,Transfer.odd]
  omega

theorem acquire (i j : Nat) :
    let d := delay i j
    let a := activation i j
    let n := i+j
    d≤a ∧ a<d+2*period n ∧ Arm n true (first n) (window i j a) ∧
      ∀ t, d≤t → t<a → signal n (window i j t)=false := by
  have h : Hot (i+j) (window i j (delay i j)) := by
    rw [window,translate]
    exact (initial i j).after _
  obtain ⟨u,g,m⟩ := h.acquire
  dsimp only [activation]
  refine ⟨Nat.le_add_right _ _,by omega,by rw [window_add];exact g,?_⟩
  intro t a b
  obtain ⟨k,rfl⟩ : ∃ k, t=delay i j+k := ⟨t-delay i j,by omega⟩
  rw [window_add];exact m k (by omega)

theorem recurring (i j : Nat) (e : enabled (run (install i j) (delay i j))) (k : Nat) :
    let n := i+j
    let t := activation i j+period n*(2*k)
    let a := window i j t
    let b := window i j (t+period n)
    read n a=⟨.drain,n,0⟩ ∧ read n b=⟨.back false,0,n⟩ ∧
      Arm n true (last n) (window i j (t+2*n)) ∧
      Arm n false (last n) (window i j (t+period n+2*n)) ∧ Quiet (install i j) := by
  have p := (decision i j).1.mp e
  have h := (acquire i j).2.2.1.repeat k
  rw [←window_add] at h
  have g := h.half
  rw [←window_add] at g
  have v := (bounds (i+j)).2.2.2
  have u := h.shift (2*(i+j)) (Nat.le_of_eq v.symm)
  have w := g.shift (2*(i+j)) (Nat.le_of_eq v.symm)
  rw [←v,←window_add] at u w
  exact ⟨h.readback.trans (launch_X _),g.readback.trans (launch_Y p),u,w,
    fun t => by rw [fires];omega⟩

end Rule30.Two.LiveCycle.Relay
