import Rule30.NorPacket

/-!
Within one instruction a stored bit decides which of two raw
commands changes. Its first NOR answer controls the second NOR
command. The second NOR answer is the operand of the programmed
gate, and the result is ready to make the next selection.
-/
namespace Rule30.NorPacket
open Packet Stride Forward Forward.Cert

variable {r : Row} {j : Int} {x : Bool} {w : Nat → Op}

private theorem packet_window (h : Ready r j x w) :
    Has r (j-912) 916 (strip (w 1) (w 0) x) := by
  have near : Has r (j-456) 456 (packet (w 0)) := h.tape 0
  have far : Has r (j-912) 456 (packet (w 1)) := h.tape 1
  have e : Has r j 4 (state x) := h.reg
  have m := near.append (m:=4) (b:=state x)
    (by rw [show j-456+↑(456:Nat)=j by omega];exact e)
  exact far.append (m:=460) (b:=Plan.Packed.join 1 456 (packet (w 0)) (state x))
    (by rw [show j-912+↑(456:Nat)=j-456 by omega];exact m)

theorem targets (h : Ready r j x w) : r (j-13) = false ∧ r (j-54) = true := by
  have q := packet_window h
  have t := start (w 1) (w 0) x
  rw [show j-13=j-912+↑(899:Nat) by omega,show j-54=j-912+↑(858:Nat) by omega,
    ← q _ (by decide),← q _ (by decide)]
  exact ⟨t.1,t.2.1⟩

private theorem recognize {u : Row} {d : Int} {n v k : Nat}
    (h : Has u d n v) (le : k+3 ≤ n) (g : triple v k x)
    (pos : j=d+k+1) : NorSweep.Gate u j (!x) false := by
  constructor
  · rw [show j-1=d+↑k by omega,← h k (by omega),g.1]
  · rw [show j=d+↑(k+1:Nat) by omega,← h _ (by omega),g.2.1]
  rw [show j+1=d+↑(k+2:Nat) by omega,← h _ (by omega),g.2.2]

private theorem answer_at {t : Nat}
    (h : NorSweep.Gate (run r t) j (!x) false) : run r (t+1) j=x := by
  have eq := h.result
  rw [Pulse.cell,show j-1+↑(1:Nat)=j by omega,← run_add] at eq
  simpa [NorSweep.nor] using eq

/-- The right command, initially zero, becomes NOT x. Its answer
is written one site lower in the right-moving frame. -/
theorem first (h : Ready r j x w) :
    NorSweep.Gate (run r 9) (j-4) (!x) false ∧ run r 10 (j-4) = x := by
  have cert := (start (w 1) (w 0) x).2.2
  have q := sound (packet_window h) cert.1
  rw [(times x false).1] at q
  have g := recognize (j:=j-4) q (k:=898) (by decide) cert.2.1 (by omega)
  exact ⟨g,answer_at g⟩

def at10 (r : Row) (j : Int) (a : Bool) := put (run r 10) (j-4) a
def at37 (r : Row) (j : Int) (a b : Bool) := put (run (at10 r j a) 27) (j-18) b

private theorem strip10 (h : Ready r j x w) (a : Bool) :
    Has (at10 r j a) (j-902) (k10 x) (t10 (w 1) (w 0) x a) := by
  have q := sound (packet_window h) (start _ _ _).2.2.2.2
  rw [(times x false).2.1,show j-912+↑(10:Nat)=j-902 by omega] at q
  have e := edited q 898 a
  rw [show j-902+↑(898:Nat)=j-4 by omega] at e
  exact e

/-- The left command, initially one, becomes NOT a, where a is
the actual first answer or any diagnostic replacement for it. -/
theorem second (h : Ready r j x w) (a : Bool) :
    NorSweep.Gate (run (at10 r j a) 26) (j-18) (!a) false ∧
    run (at10 r j a) 27 (j-18) = a := by
  have cert := middle (w 1) (w 0) x a
  have q := sound (strip10 h a) cert.1
  rw [(times x a).2.2.1] at q
  have g := recognize (j:=j-18) q (k:=857) (by decide) cert.2.1 (by omega)
  exact ⟨g,answer_at g⟩

theorem strip37 (h : Ready r j x w) (a b : Bool) :
    Has (at37 r j a b) (j-875) (k37 a) (t37 (w 1) (w 0) x a b) := by
  have q := sound (strip10 h a) (middle _ _ _ _).2.2
  rw [(times x a).2.2.2.1,show j-902+↑(27:Nat)=j-875 by omega] at q
  have e := edited q 857 b
  rw [show j-875+↑(857:Nat)=j-18 by omega] at e
  exact e

/-- The command value, the possible replacement and a third cell
carrying their OR are simultaneously accessible. -/
theorem checks (h : Ready r j x w) (a b : Bool) :
    let y := at10 r j a
    let z := at37 r j a b
    (y (j-5)=false ∧ y (j-4)=a ∧ y (j-3)=x) ∧
    (z (j-19)=false ∧ z (j-18)=b ∧ z (j-17)=!a) := by
  have ha := strip10 h a
  have hb := strip37 h a b
  have an : 900 ≤ k10 x := by cases x <;> decide
  have bn : 859 ≤ k37 a := by cases a <;> decide
  have z := controls (w 1) (w 0) x a b
  rw [ha 897 (by omega),ha 898 (by omega),ha 899 (by omega),
    hb 856 (by omega),hb 857 (by omega),hb 858 (by omega)] at z
  simp only [show j-902+↑(897:Nat)=j-5 by omega,show j-902+↑(898:Nat)=j-4 by omega,
    show j-902+↑(899:Nat)=j-3 by omega,show j-875+↑(856:Nat)=j-19 by omega,
    show j-875+↑(857:Nat)=j-18 by omega,show j-875+↑(858:Nat)=j-17 by omega] at z
  exact ⟨⟨z.1,z.2.1,z.2.2.1⟩,z.2.2.2⟩

theorem checks_next (h : Ready r j x w) (a b : Bool) :
    run (at10 r j a) 1 (j-4) = (a || x) ∧
    run (at37 r j a b) 1 (j-18) = (b || !a) := by
  obtain ⟨⟨s,t,u⟩,v,w,q⟩ := checks h a b
  simp only [run,step,localRule,show j-4-1=j-5 by omega,show j-4+1=j-3 by omega,
    show j-18-1=j-19 by omega,show j-18+1=j-17 by omega,s,t,u,v,w,q]
  simp

private theorem undisturbed (r : Row) (j : Int) (a b : Bool)
    (m : Int) (lt : m < j-31) : at37 r j a b m = run r 37 m := by
  rw [at37,put,if_neg (by omega),show (37:Nat)=10+27 by decide,run_add]
  apply light_cone
  intro i _ hi
  exact if_neg (by omega)

/-- After both diagnostic changes the full next register and
all remaining packets agree with a fresh calculation receiving b. -/
theorem complete (h : Ready r j x w) (a b : Bool) :
    Ready (run (at37 r j a b) 275) (j-144) (act (w 0) b) (fun k => w (k+1)) := by
  have out := sound (strip37 h a b) (finish _ _ _ _ _)
  rw [(times x a).2.2.2.2,show j-875+↑(275:Nat)=j-600 by omega] at out
  have both := Has.split (n:=456) (m:=4) (a:=packet (w 1))
    (b:=state (act (w 0) b)) out
  rw [show j-600+↑(456:Nat)=j-144 by omega] at both
  refine ⟨both.2,?_⟩
  intro k
  cases k with
  | zero =>
    rw [show reader.start (j-144) 0 = j-600 by
      change j-144-(456:Int)*(0+1)=j-600;omega]
    exact both.1
  | succ k =>
    intro i hi
    rw [(Forward.next h).tape (k+1) i hi,show (312:Nat)=37+275 by decide,run_add]
    apply light_cone
    intro m _ upper
    change i < 456 at hi
    change m ≤ j-144-(456:Int)*(↑(k+1:Nat)+1)+↑i+↑(275:Nat) at upper
    exact (undisturbed r j a b m (by omega)).symm

theorem unchanged10 (h : Ready r j x w) : at10 r j x = run r 10 := by
  funext i
  rw [at10,put]
  split
  · rename_i eq
    rw [eq,(first h).2]
  rfl

theorem unchanged37 (h : Ready r j x w) (a : Bool) :
    at37 r j a a = run (at10 r j a) 27 := by
  funext i
  rw [at37,put]
  split
  · rename_i eq
    rw [eq,(second h a).2]
  rfl

/-- The two original commands 0,1 have both become NOT x by
their respective read times. Exactly one has changed. -/
theorem autonomous (h : Ready r j x w) :
    r (j-13) = false ∧ r (j-54) = true ∧
    NorSweep.Gate (run r 9) (j-4) (!x) false ∧ run r 10 (j-4) = x ∧
    NorSweep.Gate (run r 36) (j-18) (!x) false ∧ run r 37 (j-18) = x ∧
    Ready (run r 312) (j-144) (act (w 0) x) (fun k => w (k+1)) := by
  have k := second h x
  rw [unchanged10 h,← run_add,← run_add] at k
  exact ⟨(targets h).1,(targets h).2,(first h).1,(first h).2,k.1,k.2,Forward.next h⟩

end Rule30.NorPacket
