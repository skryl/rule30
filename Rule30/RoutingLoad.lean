import Rule30.Routing

/-! Load the three-bit routing machine from three independently writable
physical sites. The loader performs a Toffoli with two negative controls.
The resulting packet feeds straight into a finite compiled program. -/
namespace Rule30.Routing.Triple
open Rule30.Packet Rule30.Plan.Packed

def loader : Op := ⟨8, 13, 562, 7⟩

def load (s : State) : State := (s.1,s.2.1,s.2.2 ^^ (!s.1 && !s.2.1))

/-- In increasing site order the data is A0BD100000. -/
def raw (s : State) : Nat := s.1.toNat + 4*s.2.1.toNat + 8*s.2.2.toNat + 16

private theorem safe : loader.Safe := by constructor <;> decide +kernel

theorem load_step {x : Row} {s : State} (h : loader.Present x)
    (packet : Has x 0 10 (raw s)) :
    Has (loader.turn x) 0 7 (word (load s)) := by
  have test (a b d : Bool) :
      agree 7 (evolve (join 1 13 562 (raw (a,b,d))) 8) (word (load (a,b,d))) = true := by
    decide +revert +kernel
  have all : Has x (-13) (13+10) (join 1 13 562 (raw s)) :=
    Has.append h (by change Has x (-13+↑(13:Nat)) 10 (raw s); exact packet)
  have eq := (all.after (m:=7) 8 (by decide)).replace (m:=7) (b:=word (load s))
    (by omega) (test s.1 s.2.1 s.2.2)
  intro i hi
  rw [eq _ hi]
  change run x 8 (-13+↑(8:Nat)+i) = run x 8 (0+↑i+↑(8:Nat)-↑(13:Nat))
  congr 1
  omega

def launch {C : Type} (p : Processor C State) (cs : List C) (s : State) : Row :=
  fun i => if i < 0 then
    if -(13 + (p.cells cs:Int)) ≤ i then loader.fill (p.code cs) (p.cells cs) i else false
  else (raw s).testBit i.toNat

theorem prepared {C : Type} (p : Processor C State) (size : p.size = 7) (data : p.word = word)
    (cs : List C) (s : State) : p.Prepared (loader.turn (launch p cs s)) cs (load s) := by
  have left : Op.Pins (launch p cs s) (loader.width+p.cells cs)
      (loader.fill (p.code cs) (p.cells cs)) := by
    intro i hi lo
    change -(↑(13+p.cells cs):Int) ≤ i at hi
    rw [launch,if_pos lo,if_pos (by omega)]
  have cells : Has (launch p cs s) 0 10 (raw s) := by
    intro i _
    rw [launch,if_neg (by omega)]
    simp
  obtain ⟨cmd,rest⟩ := Op.advance safe left
  refine ⟨rest, ?_⟩
  rw [size,data]
  exact load_step cmd cells

/-- Changing one of A, B, D only changes its designated input site. -/
theorem input_cells {C : Type} (p : Processor C State) (cs : List C) (a b d : Bool)
    (i : Int) (hi : 0 ≤ i) : launch p cs (a,b,d) i =
    if i = 0 then a else if i = 2 then b else if i = 3 then d else decide (i = 4) := by
  rw [launch,if_neg (by omega)]
  by_cases bound : i < 5
  · have check (u v w : Bool) (k : Fin 5) : (raw (u,v,w)).testBit k.val =
        if (k.val:Int) = 0 then u else if (k.val:Int) = 2 then v else
        if (k.val:Int) = 3 then w else decide ((k.val:Int) = 4) := by decide +revert
    have h := check a b d ⟨i.toNat,by omega⟩
    simpa [Int.toNat_of_nonneg hi] using h
  · have small (u v w : Bool) : raw (u,v,w) < 2^5 := by decide +revert
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small a b d)
      (Nat.pow_le_pow_right (by decide) (show 5 ≤ i.toNat by omega)))]
    simp [show i ≠ 0 by omega, show i ≠ 2 by omega, show i ≠ 3 by omega, show i ≠ 4 by omega]

private theorem translated (x : Row) (t : Nat) (j : Int) :
    run (loader.turn x) t j = run x (8+t) (j-5) := by
  induction t generalizing j with
  | zero =>
    change run x 8 (j+↑(8:Nat)-↑(13:Nat)) = run x 8 (j-5)
    congr 1
    omega
  | succ t ih =>
    rw [show 8+(t+1) = (8+t)+1 by omega,run,run,step,step]
    simp only [ih]
    congr 2 <;> omega

theorem launched {C : Type} (p : Processor C State) (size : p.size = 7)
    (data : p.word = word) (valid : p.Valid) (xs ys : List C) (s : State) :
    read (run (launch p (xs++ys) s) (8+p.ticks xs))
      (p.ticks xs - (p.cells xs:Int) - 5) = p.result xs (load s) := by
  have hit := (Processor.split valid xs ys (prepared p size data (xs++ys) s)).2
  rw [size,data] at hit
  have taps (i : Nat) (hi : i < 7) :
      run (launch p (xs++ys) s) (8+p.ticks xs) (p.ticks xs - (p.cells xs:Int) - 5 + i) =
      (word (p.result xs (load s))).testBit i := by
    rw [hit i hi,Processor.frame,translated]
    congr 1
    omega
  have test (a b d : Bool) :
      ((word (a,b,d)).testBit 0,(word (a,b,d)).testBit 3,(word (a,b,d)).testBit 6) =
      (a,b,d) := by decide +revert
  rw [read]
  have e := taps 0 (by decide)
  have f := taps 3 (by decide)
  have g := taps 6 (by decide)
  simp only [Int.natCast_zero,Int.add_zero] at e
  rw [show ((3:Nat):Int) = 3 by rfl] at f
  rw [show ((6:Nat):Int) = 6 by rfl] at g
  rw [e,f,g]
  exact test _ _ _

theorem execute (xs ys : List Bool) (s : State) :
    read (run (launch processor (xs++ys) s) (8+processor.ticks xs))
      (processor.ticks xs - (processor.cells xs:Int) - 5) = processor.result xs (load s) :=
  launched processor rfl rfl valid xs ys s

end Rule30.Routing.Triple
