import Rule30.FourLaunch

/-!
The timing code drives a four-place sequence of reads. Relative to
a packet's actual arrival, the first changed read is at tick 243.
The value is still there at 255, 267 and 279.
-/
namespace Rule30.Four
open Packet Plan.Packed Stride
open Diamond (Digits borrow)
open Diagonal.Packets.Ground (right)

/-- Common read dates, with j=0 the original value. -/
def date (j : Nat) := if j=0 then 552 else 546+12*j

namespace Cert

def word (b c : Bool) := join 1 500 (code b) (Twice.state c)

def route (c : Bool) (t : Nat) :=
  if !c && decide (t=279) then
    parse "31313333333331333333313313333333331313333331333133333133333333333333333333331333333333333333333333313"
  else List.replicate (t/3) true

def test (b c : Bool) (t : Nat) (v : Bool) :=
  decide (elapsed (route c t)=t) &&
    checkSteps (evolve (word b c) t) 120 504 (word b c) (route c t) &&
    decide ((evolve (word b c) t).testBit 119=v)

set_option maxRecDepth 30000
set_option maxHeartbeats 24000000

theorem old (b c : Bool) (r : Fin 4) : test b c (237-12*r.val) b=true := by
  decide +revert +kernel

theorem reached (b c : Bool) (r : Fin 7) :
    test b c (207+12*r.val) (b ^^ (decide (3≤r.val) && c))=true := by
  decide +revert +kernel

theorem read (b c u v : Bool) (j : Nat) (h : j≤4) :
    test b c (date j-beginAt u v) (b ^^ (decide (low u v<j) && c))=true := by
  have z : low u v<4 := by cases u <;> cases v <;> decide
  rw [delay]
  by_cases a : j=0
  · subst j
    rw [show date 0-(315+12*low u v)=237-12*low u v by rw [date,if_pos rfl];omega]
    simpa using old b c ⟨low u v,z⟩
  let i := 2+j-low u v
  have lt : i<7 := by unfold i;omega
  have e := reached b c ⟨i,lt⟩
  have eq : date j-(315+12*low u v)=207+12*i := by
    rw [date,if_neg a];unfold i;omega
  have k : (3≤i)=(low u v<j) := by apply propext;unfold i;omega
  rw [eq]
  simpa only [k] using e

end Cert

variable {r : Row} {l : Int} {c : Bool} {p : Digits}

theorem window (h : Ready r l c p) :
    Has r (l-500) 504 (Cert.word (p 0) c) := by
  have a : Has r (l-500) 500 (code (p 0)) := h.tape 0
  exact a.append (m:=4) (b:=Twice.state c)
    (by rw [show l-500+↑(500:Nat)=l by omega];exact h.reg)

theorem high (u v : Bool) (p : Digits) (k j : Nat) (h : j≤4) :
    right (seed u v p) (clock k+date j) (addr k)=
      (p k ^^ (decide (low u v<j) && borrow p true k)) := by
  have z := Cert.read (p k) (borrow p true k) u v j h
  rw [Cert.test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at z
  have w := window (orbit u v p k)
  simp only [Nat.zero_add] at w
  have a := sound w z.1.2 119 (by decide)
  have le : beginAt u v≤date j := by
    have x : beginAt u v≤351 := by cases u <;> cases v <;> decide
    unfold date;split <;> omega
  rw [z.1.1,← run_add,show time u v k+(date j-beginAt u v)=clock k+date j by
    unfold time;omega,show index u v k-500+↑(date j-beginAt u v:Nat)+↑(119:Nat)=
      addr k+↑(clock k+date j:Nat) by unfold index addr time;omega] at a
  exact a.symm.trans z.2

end Rule30.Four
