import Rule30.LampRelayGuard

/-!
The source is Jump's remote gate. The same western row serves every
gate and all its inputs at a given distance. At the end of startup
the whole row, in the chosen coordinates, is a Quick row.
-/
namespace Rule30.Quick.LampRelay

open Seven.Jump (time front select schedule)

set_option Elab.async false
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def rail : Decade.Rail := fun i => wall 0 (6+i)
def socket := Decade.rewind rail control 0 21
def panel (n : Nat) := Decade.rewind socket schedule 0 (time n)
def choice (g : Fin 16) (a b : Bool) := Seven.Jump.pulse (select g) a b
def launch (n : Nat) := time n + 21

def load (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) := Seven.Jump.word n (select g) a b u
def initial (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  Decade.packed (panel n) (load n g a b u)
def address (n : Nat) (x : Nat) := Decade.word x schedule (time n)
def route (n : Nat) (x : Nat) := Decade.word (address n x) control 21
def memory (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat) :=
  route n (load n g a b u) >>> station (choice g a b)

variable {p : Bool} {x : Nat}

theorem common (p : Bool) (j : Nat) : rail j=wall 0 (station p+j) := by
  cases p
  · rfl
  change wall 0 (6+j)=wall 0 (13+j)
  match j with
  | 0 | 1 => rfl
  | j+2 =>
    unfold wall
    rw [show slot (6+(j+2))=slot (13+(j+2)) by unfold slot;split <;> split <;> omega]

theorem mount (e : Frame p x) : view p (Decade.packed rail x)=row (x >>> station p) := by
  funext i
  rw [view,row]
  by_cases l : ↑(station p)+i≤0
  · rw [Decade.packed,if_pos l,common p,
      show station p+(-(↑(station p)+i):Int).toNat=(-i).toNat by omega,left _ _ (by omega)]
  by_cases m : i≤0
  · let j := (↑(station p)+i-1).toNat
    have f := e ⟨j,by unfold j;omega⟩
    rw [Decade.packed,if_neg l,left _ _ m]
    change x.testBit j=wall 0 (station p-1-j) at f
    rw [show station p-1-j=(-i).toNat by unfold j;omega] at f
    exact f
  obtain ⟨j,rfl⟩ : ∃ j : Nat,i=1+↑j := ⟨(i-1).toNat,by omega⟩
  rw [show (↑(station p):Int)+(1+↑j)=1+↑(station p+j:Nat) by omega,
    Decade.east,right,Nat.testBit_shiftRight]

variable (n : Nat) (g : Fin 16) (a b : Bool) (u : Nat)

theorem data : Agree (address n (load n g a b u)) (front (choice g a b)) 25 :=
  (Seven.Jump.prepared n (select g) a b).payload_word (Seven.Jump.source_word _ _ _ _ _)

theorem valid : Decade.Accepts (load n g a b u) schedule (time n) :=
  (Seven.Jump.prepared n (select g) a b).accepts (Seven.Jump.source_word _ _ _ _ _)

theorem arrives : run (initial n g a b u) (time n)=
    Decade.start rail control 21 (address n (load n g a b u)) :=
  (valid n g a b u).final socket

theorem entry : Entry (choice g a b) (route n (load n g a b u)) :=
  routed (data n g a b u)

theorem ready : Ready (memory n g a b u) := (entry n g a b u).2.1

theorem complete : run (initial n g a b u) (launch n)=
    Decade.packed rail (route n (load n g a b u)) := by
  rw [launch,run_add,arrives]
  exact (accepts (data n g a b u)).final rail

theorem active (t : Nat) :
    view (choice g a b) (run (initial n g a b u) (launch n+t))=run (row (memory n g a b u)) t := by
  rw [run_add,shift,complete,mount (entry n g a b u).1];rfl

theorem quiet (t : Nat) (l : t<launch n) (q : Bool) : ¬guard q (run (initial n g a b u) t) := by
  have h := data n g a b u
  by_cases k : t<time n
  · apply incoming (d:=time n) (by unfold time;omega) _ _ t k q
    · intro i m
      exact ((valid n g a b u).pin socket i m).trans (Seven.zero i)
    rw [run_add,arrives,(accepts h).pin rail 2 (by decide)]
    rfl
  let j := t-time n
  have m : j<21 := by unfold launch at l;unfold j;omega
  rw [show t=time n+j by unfold j;omega,run_add,arrives,(accepts h).run rail j (by omega)]
  exact fun e => absent h j m q (six e)

end Rule30.Quick.LampRelay
