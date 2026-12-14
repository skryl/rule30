import Rule30.TransitJunctionSite
import Rule30.TransitJunctionPair

/-!
The upper answer is the physical stop bit of the next launch. The
scanner complements it. A lower handler consumes the earlier answer
and updates two independent sites. The scan's new bit is a literal
result of the next gate and a control for further writes.
-/
namespace Rule30.Transit.Junction
open Ruler Panel
open HeadContact (Train Reaches Stops probe write)

theorem answer (f : Test) (n : Nat) :
    let u := input f n
    (u.d ^^ f u.a u.b)= !odd n := by
  simp [input]

def contact (e : Train) (i n : Nat) := launch e i n+e.duration i

variable {e : Train} {i : Nat}

namespace Site
variable (s : Site e i) (f : Test) (n : Nat)

def loadAt := fetch s.v f n
def releaseAt := send s.v f n
def handleAt := useAt s.v n
def answerAt := reply s.v n

theorem evaluation :
    read (frame e.seed (s.loadAt f n)) (e.ray i+3)=input f n ∧
    read (frame e.seed (s.releaseAt f n)) (e.ray i+3)=output n := by
  have u := fetched s.v f n
  have v := sent s.v f n
  rw [s.origin,s.address] at u v
  exact ⟨u,v⟩

theorem issued :
    frame e.seed (s.releaseAt f n) (e.ray i)= !odd n := by
  have v := shared_bit s.v f n
  rw [s.origin,s.address] at v
  exact v

theorem logic :
    let u := read (frame e.seed (s.loadAt f n)) (e.ray i+3)
    frame e.seed (s.releaseAt f n) (e.ray i)=(u.d ^^ f u.a u.b) := by
  dsimp only
  rw [(s.evaluation f n).1,s.issued,answer]

theorem handlers :
    read (frame e.seed (s.handleAt n)) (e.ray i)=rotate (output n) ∧
    read (frame e.seed (s.answerAt n)) (e.ray i)=rotate (output (n+1)) := by
  have b := consumed s.v n
  have c := answered s.v n
  rw [s.origin,s.address] at b c
  exact ⟨b,c⟩

theorem receives :
    let d := frame e.seed (s.releaseAt f n) (e.ray i)
    let u := read (frame e.seed (s.handleAt n)) (e.ray i)
    let v := read (frame e.seed (s.answerAt n)) (e.ray i)
    u.a=d ∧ v.a= !d ∧ v.b=(u.b ^^ !d) ∧ v.d=(u.d ^^ (!d && u.b)) := by
  dsimp only
  rw [s.issued,(s.handlers n).1,(s.handlers n).2]
  exact ⟨rfl,response n⟩

theorem decision :
    let x := frame e.seed (launch e i n)
    let d := frame e.seed (s.releaseAt f n) (e.ray i)
    x (e.ray i)=d ∧ probe x e.site (e.distance i)=d ∧
      (Stops x e.site (e.distance i) ↔ d=true) ∧
      (Reaches x e.site (e.distance (i+1)) ↔ d=false) ∧
      frame e.seed (contact e i n) (e.ray i)= !d := by
  have h := armed (e:=e) (i:=i) n
  have val : frame e.seed (launch e i n) (e.ray i)= !odd n := by
    have v := (visit e i (n:=n) (l:=0) (by simp)).1
    have eq : HeadContact.digit n 0=odd n := by
      simp [HeadContact.digit,odd,show 1≤n%2 ↔ n%2=1 by omega]
    rw [eq] at v
    exact v
  dsimp only
  rw [s.issued,h.read,h.stops,reached,contact,add,h.cross,val]
  simp [odd,Nat.dvd_iff_mod_eq_zero,show (n+1)%2=0 ↔ n%2=1 by omega]

theorem recaptured :
    let d := frame e.seed (contact e i n) (e.ray i)
    frame e.seed (s.answerAt n) (e.ray i)=d ∧
      frame e.seed (s.releaseAt f (n+1)) (e.ray i)=d ∧
      frame e.seed (s.loadAt f (n+1)) (e.ray i)=
        (d ^^ f (mid (n+1)) (high (n+1))) := by
  have b := congrArg Data.d (s.evaluation f (n+1)).1
  simp only [Panel.read,Cells.read,Panel.cells,show e.ray i+3-3=e.ray i by omega] at b
  dsimp only
  rw [(s.decision f n).2.2.2.2,s.issued,s.issued,Bool.not_not,b,input,next,Bool.not_not]
  exact ⟨congrArg Data.a (s.handlers n).2 |>.trans
    (by simp [rotate,output,next]),rfl,rfl⟩

end Site
end Rule30.Transit.Junction
