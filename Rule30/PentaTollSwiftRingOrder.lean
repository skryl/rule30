import Rule30.PentaTollSwiftRingWire

/-! The channel carries zeros as well as ones. Label A by false
and B by true. Deleting zero-valued symbols on both sides still
satisfies the ordered-high law at every prefix of the raw contacts. -/
namespace Rule30.Penta.Toll.Swift.Ring
open Eye (record merge names)
set_option Elab.async false

def inlet (j : Nat) := decide (j%4=1)
def outlet (k : Nat) := decide (k%12=5)
def initial (a b : Bool) : List Bool := (if a then [false] else []) ++ (if b then [true] else [])

/-- Number of designated contacts strictly before tap k. -/
def cut (k : Nat) := 4*(k/12)+min (k%12) 3+(if 5<k%12 then 1 else 0)

theorem enqueue {k : Nat} (h : Active k) :
    cut (k+1)=cut k+1 ∧ contact (cut k)=k ∧ inlet (2+cut k)=outlet k := by
  unfold Active at h
  refine ⟨?_,?_,?_⟩
  · unfold cut;split <;> split <;> omega
  · unfold contact cut;split <;> split <;> omega
  unfold inlet outlet cut
  apply decide_eq_decide.mpr
  split <;> omega

theorem empty {k : Nat} (h : ¬Active k) : cut (k+1)=cut k := by
  unfold Active at h
  unfold cut
  split <;> split <;> omega

/-- Immediately before consuming slot j, the backlog in bits
is two, four, four, three in the four successive phases. -/
theorem occupancy (j : Nat) :
    2+cut (3*j)=j+(if j%4=0 then 2 else if j%4=3 then 3 else 4) := by
  unfold cut
  split <;> split <;> first | omega | split <;> omega

theorem item (a v : Nat → Bool) (j : Nat) : record a v j 1=if v j then [a j] else [] := by
  rw [record,Pitch.slide,names]
  cases v j <;> rfl

def FIFO (x : Row) (a b : Bool) :=
  ∀k,record inlet (register x) 0 (2+cut k)=initial a b++record outlet (taps x) 0 k

theorem Input.fifo {x : Row} {a b : Bool} (h : Input x a b) : FIFO x a b := by
  intro k
  induction k with
  | zero =>
    change record inlet (register x) 0 (1+1)=initial a b++[]
    rw [merge,Nat.zero_add,item,item,h.receives,h.receives,List.append_nil]
    rfl
  | succ k ih =>
    rw [merge outlet _ 0 k 1,Nat.zero_add,item]
    by_cases s : Active k
    · obtain ⟨m,c,e⟩ := enqueue s
      rw [m,←Nat.add_assoc,merge,Nat.zero_add,ih,item,e,Nat.add_comm 2 (cut k),
        h.returnBit,c,List.append_assoc]
    rw [empty s,h.dark _ s,if_neg (by decide),List.append_nil,ih]

end Rule30.Penta.Toll.Swift.Ring
