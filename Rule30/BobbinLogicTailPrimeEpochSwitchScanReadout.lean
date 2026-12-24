import Rule30.BobbinLogicTailPrimeEpochSwitchScanCycle

/-! The low bit, selector and operand are available simultaneously
in three consecutive physical sites. The same two-sweep controller
can be installed above any finite number of free pairs. -/

namespace Rule30.WriteChain.Scan.Cycle

set_option maxHeartbeats 4000000

def digits (z : State) := (z.1,z.2 0)

def decode (a b d : Bool) : Bool × Cell := (!a,a ^^ b,!d)

theorem decoded (z : State) :
    let v := simultaneous (record z)
    decode (get (v 1)).1 (get (v 2)).2 (get (v 2)).1 = digits z := by
  have e : ∀l h d : Bool,
      let v := simultaneous (record (l,fun _ => (h,d)))
      decode (get (v 1)).1 (get (v 2)).2 (get (v 2)).1 = (l,h,d) := by decide +kernel
  exact e z.1 (z.2 0).1 (z.2 0).2

def observe (w : Wave) (c : Bool) (t : Nat) := decode (w c t 5) (w c t 6) (w c t 7)

theorem read {w : Wave} {c : Bool} {t : Nat} {z : State}
    (e : Agree 3 (rowWord w c 1 t) (simultaneous (record z))) :
    observe w c t = digits z := by
  have a := decoded z
  dsimp only at a
  rw [←e 1 (by decide),←e 2 (by decide),rawPair,rawPair] at a
  exact a

/-- Choose all n+1 pairs independently. The next two sweeps do not
wait for the end of this data or for the return of the full prefix. -/
theorem installed (c : Bool) (z : State) (n : Nat) (outer : Row) (t : Nat) :
    let w := ordinary (strip (record z) (n+3) outer) 0
    let current := machine c z t
    Agree (n+3) (word w c 1 (2*t)) (record current) ∧
    Agree (n+3) (rowWord w c 1 (2*t)) (simultaneous (record current)) ∧
    observe w c (2*t)=digits current := by
  have e := forever (record z) (n+3) outer c (2*t)
  dsimp only at e
  rw [run] at e
  exact ⟨e.1,e.2,read (fun i hi => e.2 i (by omega))⟩

end Rule30.WriteChain.Scan.Cycle
