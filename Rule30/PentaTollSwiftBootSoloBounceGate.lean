import Rule30.PentaTollSwiftBootSoloBouncePacket

/-! A two-input test on fresh rows. Only the packet and site 29
depend on the two inputs. Eight sampled levels at site 220 suffice
to certify the NAND value, two visits to one lamp, a regenerated
station packet, and an eastern path from each operand. -/
namespace Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 1600000

def gate (e : Row) (a : Bool) : Row := fun i=>if i=29 then !a else e i
def board (e : Row) (a b : Bool) := row b (gate e a)
def Nand (e : Row) := ∀a b : Bool,
  read (finite 2 b (gate e a))=true ∧ second (finite 2 b (gate e a))=(!(a && b))

theorem shift (e : Row) (b : Bool) (i : Int) :
    board e false b i≠board e true b i ↔ i=29 := by
  simp only [board,row,make,gate]
  split
  · simp;omega
  split
  · simp;omega
  split <;> simp_all

theorem diff (i : Nat) (l : i<8) :
    (code false).testBit i≠(code true).testBit i ↔ i=2 ∨ i=4 ∨ i=6 := by
  have : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem change (e : Row) (a : Bool) (i : Int) :
    board e a false i≠board e a true i ↔ i=2 ∨ i=4 ∨ i=6 := by
  simp only [board,row,make]
  split
  · simp;omega
  split
  · rw [diff _ (by omega)];omega
  simp;omega

variable {e : Row}

theorem Nand.raw (h : Nand e) (a b : Bool) :
    read (board e a b)=true ∧ second (board e a b)=(!(a && b)) := by
  obtain ⟨g,r⟩ := h a b
  rw [(short _ _).1] at g
  rw [(short _ _).2] at r
  exact ⟨g,r⟩

theorem Nand.signal (h : Nand e) (a b : Bool) :
    let x := board e a b
    run x 1 3=b ∧ run x 3 3=b ∧ run x 139075 3=(!(a && b)) ∧
      run x 139077 3=(!(a && b)) ∧ ready (run x 139074) (!(a && b)) := by
  have f : ready (board e a b) b := start b (gate e a)
  have u := h.raw a b
  have t := again f u.1
  have r := recover f u.1
  rw [u.2] at t r
  exact ⟨(emit f).1,(emit f).2.2,t.2.1,t.2.2.2,r⟩

theorem Nand.west (h : Nand e) (a b c d : Bool) (i : Int) (l : i≤220) :
    tail (board e a b) i=tail (board e c d) i :=
  common (start b (gate e a)) (start d (gate e c)) ((h.raw a b).1.trans (h.raw c d).1.symm) i l

def returns (x y : Row) (i : Int) :=
  ∃j : Int,221≤j ∧ j≤69757 ∧ EyeLatch.Trail x y i 69193 j ∧
    EyeLatch.Trail (tail x) (tail y) j 69537 220

theorem via {x y : Row} (v : ∀i,i≤220 → tail x i=tail y i)
    (r : second x≠second y) : ∃i,x i≠y i ∧ returns x y i := by
  rw [second,second,show 138730=69193+69537 by decide,run_add,run_add] at r
  obtain ⟨j,d,s⟩ := EyeLatch.follows r
  obtain ⟨i,g,c⟩ := EyeLatch.follows d
  have u : ¬j≤220 := fun l=>d (v j l)
  have := EyeLatch.bounds s
  exact ⟨i,g,j,by omega,by omega,c,s⟩

theorem Nand.side (h : Nand e) : returns (board e false true) (board e true true) 29 := by
  obtain ⟨i,g,r⟩ := via (h.west false true true true) (by
    rw [(h.raw _ _).2,(h.raw _ _).2];decide)
  rw [(shift _ _ _).mp g] at r
  exact r

theorem Nand.packet (h : Nand e) :
    ∃i,(i=2 ∨ i=4 ∨ i=6) ∧ returns (board e true false) (board e true true) i := by
  obtain ⟨i,g,r⟩ := via (h.west true false true true) (by
    rw [(h.raw _ _).2,(h.raw _ _).2];decide)
  exact ⟨i,(change _ _ _).mp g,r⟩

end Rule30.Penta.Toll.Swift.Hold.Boot.Solo.Bounce.Pulse
