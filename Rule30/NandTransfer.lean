import Rule30.NandPair

/-!
One 312-tick transfer. Two source NOR answers determine
the choice. The updated preloaded commands are both read
after 160 ticks, and the NAND result is ready at tick 312.
-/
namespace Rule30.NandPair
open Packet Stride Cert
open Forward (put)
open Forward.Cert (edited)
open NorPacket (triple)

variable {r : Row} {j : Int} {x : Bool} {w : Nat → Data}

private theorem packet_window (h : Ready r j x w) :
    Has r (j-932) 936 (block (w 1) (w 0) x) := by
  have near : Has r (j-466) 466 (packet (w 0)) := h.tape 0
  have far : Has r (j-932) 466 (packet (w 1)) := h.tape 1
  have e : Has r j 4 (Forward.state x) := h.reg
  have m := near.append (m:=4) (b:=Forward.state x)
    (by rw [show j-466+↑(466:Nat)=j by omega];exact e)
  exact far.append (m:=470) (b:=Plan.Packed.join 1 466 (packet (w 0)) (Forward.state x))
    (by rw [show j-932+↑(466:Nat)=j-466 by omega];exact m)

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

/-- The first source NOR gate. -/
theorem first (h : Ready r j x w) :
    NorSweep.Gate (run r 9) (j-4) (!x) false ∧ run r 10 (j-4) = x := by
  have cert := start (w 1) (w 0) x
  have q := sound (packet_window h) cert.1
  rw [(NorPacket.times x false).1] at q
  have g := recognize (j:=j-4) q (k:=918) (by decide) cert.2.1 (by omega)
  exact ⟨g,answer_at g⟩

def at10 (r : Row) (j : Int) (a : Bool) := put (run r 10) (j-4) a
def at37 (r : Row) (j : Int) (a b : Bool) := put (run (at10 r j a) 27) (j-18) b

theorem strip10 (h : Ready r j x w) (a : Bool) :
    Has (at10 r j a) (j-922) (k10 x) (t10 (w 1) (w 0) x a) := by
  have q := sound (packet_window h) (start _ _ _).2.2
  rw [(NorPacket.times x false).2.1,show j-932+↑(10:Nat)=j-922 by omega] at q
  have e := edited q 918 a
  rw [show j-922+↑(918:Nat)=j-4 by omega] at e
  exact e

/-- The second source gate uses the actual first answer. -/
theorem second (h : Ready r j x w) (a : Bool) :
    NorSweep.Gate (run (at10 r j a) 26) (j-18) (!a) false ∧
    run (at10 r j a) 27 (j-18) = a := by
  have cert := middle (w 1) (w 0) x a
  have q := sound (strip10 h a) cert.1
  rw [(NorPacket.times x a).2.2.1] at q
  have g := recognize (j:=j-18) q (k:=877) (by decide) cert.2.1 (by omega)
  exact ⟨g,answer_at g⟩

theorem strip37 (h : Ready r j x w) (a b : Bool) :
    Has (at37 r j a b) (j-895) (k37 a) (t37 (w 1) (w 0) x a b) := by
  have q := sound (strip10 h a) (middle _ _ _ _).2.2
  rw [(NorPacket.times x a).2.2.2.1,show j-922+↑(27:Nat)=j-895 by omega] at q
  have e := edited q 877 b
  rw [show j-895+↑(877:Nat)=j-18 by omega] at e
  exact e

private theorem undisturbed (r : Row) (j : Int) (a b : Bool)
    (m : Int) (lt : m < j-31) : at37 r j a b m = run r 37 m := by
  rw [at37,put,if_neg (by omega),show (37:Nat)=10+27 by decide,run_add]
  apply light_cone
  intro i _ hi
  exact if_neg (by omega)

/-- After both diagnostic changes the full next register and
all remaining packets agree with a fresh calculation receiving b. -/
theorem complete (h : Ready r j x w) (a b : Bool) :
    Ready (run (at37 r j a b) 275) (j-154) (nand b (w 0).1) (fun k => w (k+1)) := by
  have out := sound (strip37 h a b) (finish _ _ _ _ _)
  rw [(NorPacket.times x a).2.2.2.2,show j-895+↑(275:Nat)=j-620 by omega] at out
  have both := Has.split (n:=466) (m:=4) (a:=packet (w 1))
    (b:=Forward.state (nand b (w 0).1)) out
  rw [show j-620+↑(466:Nat)=j-154 by omega] at both
  refine ⟨both.2,?_⟩
  intro k
  cases k with
  | zero =>
    rw [show reader.start (j-154) 0 = j-620 by
      change j-154-(466:Int)*(0+1)=j-620;omega]
    exact both.1
  | succ k =>
    intro i hi
    have normal : Ready (run r 312) (j-154) (nand x (w 0).1) (fun k => w (k+1)) := by
      have eq := h.next valid
      rw [show j+↑reader.ticks-↑reader.width=j-154 by change j+(312:Int)-466=j-154;omega] at eq
      exact eq
    rw [normal.tape (k+1) i hi,show (312:Nat)=37+275 by decide,run_add]
    apply light_cone
    intro m _ upper
    change i < 466 at hi
    change m ≤ j-154-(466:Int)*(↑(k+1:Nat)+1)+↑i+↑(275:Nat) at upper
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

theorem read (h : Ready r j x w) : r j = x := by
  have e := h.reg 0 (by decide)
  change (Forward.state x).testBit 0 = r (j+↑(0:Nat)) at e
  cases x <;> simpa [Forward.state] using e.symm

/-- Both command bits come from the initial packet independently
of either source answer. -/
theorem preloaded (h : Ready r j x w) (a b : Bool) :
    let v := run (at37 r j a b) 118
    v (j-96) = (w 0).1 ∧ v (j-69) = (w 0).2 := by
  have cert := old (w 1) (w 0) x a b
  have u := sound (strip37 h a b) cert.1
  rw [(times false a b).1,show j-895+↑(118:Nat)=j-777 by omega] at u
  have z := cert.2
  rw [u _ (by decide),u _ (by decide),show j-777+↑(681:Nat)=j-96 by omega,
    show j-777+↑(708:Nat)=j-69 by omega] at z
  exact z

theorem selected (h : Ready r j x w) (a b : Bool) :
    let v := at37 r j a b
    NorSweep.Gate (run v 123) (j-91) ((w 0).1 ^^ !b) false ∧
    NorSweep.Gate (run v 123) (j-64) ((w 0).2 ^^ b) false ∧
    run v 124 (j-91) = ((w 0).1 ^^ b) ∧
    run v 124 (j-64) = !((w 0).2 ^^ b) := by
  have cert := new (w 1) (w 0) x a b
  have u := sound (strip37 h a b) cert.1
  rw [(times (w 0).2 a b).2,show j-895+↑(123:Nat)=j-772 by omega] at u
  have one := recognize (j:=j-91) u (k:=680) (by decide) cert.2.1 (by omega)
  have two := recognize (j:=j-64) u (k:=707) (by decide) cert.2.2 (by omega)
  have v := answer_at one
  have z := answer_at two
  rw [show (!((w 0).1 ^^ b))=((w 0).1 ^^ !b) by cases (w 0).1 <;> cases b <;> decide] at one
  rw [Bool.not_not] at two
  exact ⟨one,two,v,z⟩

theorem autonomous (h : Ready r j x w) :
    NorSweep.Gate (run r 9) (j-4) (!x) false ∧ run r 10 (j-4) = x ∧
    NorSweep.Gate (run r 36) (j-18) (!x) false ∧ run r 37 (j-18) = x ∧
    run r 155 (j-96) = (w 0).1 ∧ run r 155 (j-69) = (w 0).2 ∧
    NorSweep.Gate (run r 160) (j-91) ((w 0).1 ^^ !x) false ∧
    NorSweep.Gate (run r 160) (j-64) ((w 0).2 ^^ x) false ∧
    run r 161 (j-91) = ((w 0).1 ^^ x) ∧ run r 161 (j-64) = !((w 0).2 ^^ x) ∧
    Ready (run r 312) (j-154) (nand x (w 0).1) (fun k => w (k+1)) := by
  have same : at37 r j x x = run r 37 := by
    rw [unchanged37 h,unchanged10 h,← run_add]
  have a := second h x
  rw [unchanged10 h,← run_add,← run_add] at a
  have b := preloaded h x x
  have c := selected h x x
  have d := complete h x x
  simp only [same,← run_add] at b c d
  exact ⟨(first h).1,(first h).2,a.1,a.2,b.1,b.2,c.1,c.2.1,c.2.2.1,c.2.2.2,d⟩

end Rule30.NandPair
