import Rule30.Crossing.SecondArchive

/-!
The terminal field for the growing archive also carries another bit.
Five ticks after each ordinary sender appears, the sender's own two
data rays contain NAND of the two inputs and the extra bit. The next
address keeps the control and toggles the extra bit if enabled.
-/
namespace Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo
open Packet Plan.Packed Routing Strip

/-- Four states, in the order 00, 01, 10, 11. -/
def code (c b : Bool) :=
  if c then (if b then 0x32fe else 0x1dbe)
  else (if b then 0x386f else 0x086f)

def Ready (x : Row) (c b : Bool) := Same x ground 0 ∧ Has x 0 14 (code c b)

def second (x : Row) := front x 5
def pair (x : Row) (a b : Bool) := x 0 = a ∧ x 4 = b

def track (c b : Bool) : Nat → Bool
  | 0 => b
  | j+1 => track c b j ^^ c

theorem even (c b : Bool) (j : Nat) : track c b (2*j) = b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,track,track,ih]
    cases c <;> cases b <;> rfl

theorem odd (c b : Bool) (j : Nat) : track c b (2*j+1) = (b ^^ c) := by
  rw [track,even]

variable {x : Row} {c b : Bool}

theorem present (h : Same x ground 0) : terminal.Present x := by
  apply Op.Present.other (x:=ground) _ h
  have z : Has ground (-24) 24 (dock >>> 1876) := by
    intro i hi
    rw [Nat.testBit_shiftRight,ground,if_neg (by omega),
      show ((-24+(i:Int)+1900).toNat=1876+i) by omega]
  exact z.replace (by decide) (by decide +kernel)

theorem Ready.bank (h : Ready x c b) : Switch.bank x (!c) c :=
  h.2.replace (by decide) (by cases c <;> cases b <;> decide +kernel)

theorem Ready.ordinary (h : Ready x c b) : Dock.Ready x (!c,c) :=
  ⟨h.1,h.bank,by unfold Live;cases c <;> decide⟩

theorem Ready.late (h : Ready x c b) : pair (second x) (!(c && b)) b := by
  have p : (evolve (code c b) 5).testBit 0 = !(c && b) ∧
      (evolve (code c b) 5).testBit 4 = b := by cases c <;> cases b <;> decide +kernel
  have e : ∀ i : Fin 5, (evolve (code c b) 5).testBit i.val = second x i.val := by
    intro i
    have k := (sound h.2 (w:=5) (z:=evolve (code c b) 5)
      (bs:=if c && b then [false,false,true] else
        if !c && !b then [false,true,false] else [true,false,false])
      (by cases c <;> cases b <;> decide +kernel)).1
    rw [show elapsed (if c && b then [false,false,true] else
      if !c && !b then [false,true,false] else [true,false,false])=5 by
        cases c <;> cases b <;> decide] at k
    simpa only [second,Int.zero_add] using k i i.isLt
  exact ⟨(e 0).symm.trans p.1,(e 4).symm.trans p.2⟩

private def schedule (c b : Bool) : List Bool :=
  if c && b then [false,false,true,true,true,false,true]
  else if !c && !b then [false,true,true,false,false,true,true]
  else [true,true,true,true,true]

theorem Ready.step (h : Ready x c b) : Ready (terminal.turn x) c (b ^^ c) := by
  refine ⟨turn h.1,?_⟩
  rw [Connect.turn_eq]
  exact moved (present h.1) h.2 (bs:=schedule c b)
    (by cases c <;> cases b <;> decide) (by cases c <;> cases b <;> decide +kernel)

theorem Ready.all (h : Ready x c b) (k : Nat) :
    Ready (shift x k) c (track c b k) := by
  induction k with
  | zero => rw [shift_zero];exact h
  | succ k ih => rw [shifted,track];exact ih.step

theorem physical (h : Ready x c b) (k : Nat) :
    let d := track c b (k+1)
    let y := -(9:Int)*k
    run x (15*k+2) (y-22) = true ∧ run x (15*k+2) (y-18) = true ∧
    run x (15*k+15) (y-9) = !c ∧ run x (15*k+15) (y-5) = c ∧
    run x (15*k+20) (y-4) = !(c && d) ∧ run x (15*k+20) y = d := by
  have e := (h.all k).ordinary.preload.cells
  have p := (h.all (k+1)).bank.cells
  have a := (h.all (k+1)).late
  have b := e.2.2.2.2.1
  have u := e.1
  have v := p.1
  have w := p.2.2.2.2.1
  rw [before,shift,Connect.local_eq,←combine] at b u
  rw [shift,Nat.mul_succ] at v w
  rw [pair,second,shift,Connect.local_eq,←combine,Nat.mul_succ] at a
  dsimp only
  unfold atSite front at b u v w a
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · rw [←u];congr 1;omega
  · rw [←b];congr 1;omega
  · rw [←v];congr 1;omega
  · rw [←w];congr 1;omega
  · rw [←a.1];congr 1;omega
  · rw [←a.2];congr 1;omega

end Rule30.PhaseReader.Memory.Route.Waves.Dock.Echo
