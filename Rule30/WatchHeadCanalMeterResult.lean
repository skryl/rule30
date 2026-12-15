import Rule30.WatchHeadCanalMeterSource

/-! Two precise interfaces. At a singleton, a six-site word is
enough to release. At a pair, the deposited second bit alone suffices
if the field to its west is intact. All higher cells are unrestricted. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter

def PairInput (x : Row) (b : Bool) :=
  (∀i : Nat,3≤i → x (0-↑i)=ground 31 i) ∧ x (-2)=b

variable {x : Row} {b : Bool} {y : Nat → Row} {j : Nat}

theorem PairInput.accepted (p : PairInput x b) : Stored x b := by
  have q : ∀i : Fin 38,(storage b).testBit i.val=ground 31 (40-i.val) := by
    cases b <;> decide +kernel
  have v : ∀i : Nat,ground 31 (i+41)=ground 6 i := by
    intro i
    rw [ground,skew]
    rfl
  refine ⟨?_,?_⟩
  · intro i
    rw [show (-41:Int)-↑i=0-↑(i+41:Nat) by omega,p.1 _ (by omega),v]
  intro i l
  by_cases u : i=38
  · subst i
    rw [show (-40:Int)+↑(38:Nat)= -2 by decide,p.2]
    cases b <;> decide
  rw [show (-40:Int)+↑i=0-↑(40-i:Nat) by omega,p.1 _ (by omega)]
  exact q ⟨i,by omega⟩

theorem PairInput.read (p : PairInput x b) :
    Pair x b ∧ Single (run x 7) b ∧
      ∀v,Single (run (trial x (-2) v) 7) v :=
  ⟨p.accepted.pair,p.accepted.read,fun v => (p.accepted.set v).read⟩

theorem pairRelease (p : PairInput (y (26*j+19)) false)
    (g : ∀t<26*j+19,y t (-26)=beat t)
    (q : ∀i,y (26*j+19+i)=run (y (26*j+19)) i) :
    Remainder y j := reread g p.accepted q

theorem singleRelease (p : Low (y (26*j))) (g : Waiting y j)
    (q : ∀i,y (26*j+i)=run (y (26*j)) i) :
    Released y j := release g p q

theorem live (n j : Nat) :
    let y := run (source n false)
    Active y ∧ Ready (y (26*j)) true ∧ Stored (y (26*j+19)) true ∧
      Released (interrupt y j) j ∧ Waiting (changeData y j) j ∧
      Remainder (changeData y j) j := by
  have h := negative n
  have u : Intact (run (source n false)) (26*j+19) := prior (h _)
  exact ⟨h.active,steady (h (26*j)),u.stored,h.stopAt _,h.stopLater _⟩

theorem generated (n : Nat) :
    let y := run (source n true)
    (∀j<laps n,Ready (y (26*j)) true) ∧ Arrival (y (26*laps n)) ∧
    Released y (laps n) ∧ Active (restore y (laps n)) ∧
    (∀j<laps n,Command y (26*j) ∧ Command y (26*j+19)) ∧
    Command y (26*laps n) ∧ Command y (26*laps n+19) ∧ Command y (26*laps n+26) := by
  have h := positive n
  exact ⟨h.ready,h.arrival,h.release,h.cancel,
    fun j l => (h.release.1.1 j l).commands,h.release.2.1.commands⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
