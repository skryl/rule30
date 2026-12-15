import Rule30.ForwardBounceProbe

/-!
The physical search implements the record law on every installed
Queue. A hold follows the same rays. The seat condition allows a
fresh left-moving search from these exact rays even after a write.
-/
namespace Rule30.ForwardBounce
open Rotor.Front.Pair.Compass
open Queue (panel data code launch)
open Queue.Echo (rows)
open Pulse (Word)
open CTS (Program)
open ForwardTandem (Film Aligned Cursor)
open ForwardDuet (Seat drive entry)

def Live (p : Program) (L : Film) (O : Nat) (a : Desk) :=
  ∃ r, Aligned p L ⟨a.time,r⟩ (O+a.time) ∧ Seat L ⟨a.time,r⟩ a.scene

def start (d : Nat) (x : Row) : Desk := ⟨1,entry d x,0⟩

variable {p : Program} {L : Film} {O t j : Nat}

private theorem high (h : ∀ k, L k=(panel p).stream (O+k)) (e : 0<O+t) :
    ∃ r, Aligned p L ⟨t,r⟩ (O+t) := by
  obtain ⟨r,u⟩ := ForwardTandem.present p _ e
  rw [←h] at u
  refine ⟨r,e,?_,u⟩
  intro n
  rw [h,Nat.add_assoc]

theorem follows (h : ∀ k, L k=(panel p).stream (O+k)) :
    Follows O (data p).length (chase (data p).length) (Live p L O) := by
  refine ⟨chase_unique,?_,?_⟩
  · rintro a j ⟨r,f,g⟩ ⟨m,e⟩
    have u := f.new e
    obtain ⟨s,z⟩ := high h (t:=a.time+2^j) (by have := Nat.two_pow_pos j;omega)
    have l : s<r := by
      by_cases k : r≤s
      · have i := (ForwardTandem.clear ..).mp u s k z.high.1
        have o : L (a.time+2^j) s=true := z.high.2.1
        rw [o] at i
        contradiction
      omega
    exact ⟨_,search (lag:=a.lag) f g e,⟨s,z,ForwardDuet.handoff f g rfl l u⟩,by simp [Nat.add_assoc]⟩
  rintro a j u k ⟨r,f,g⟩ ⟨m,e⟩ v ⟨n,z⟩ q
  have y := f.positive
  obtain ⟨s,b⟩ := high h (t:=u) (by omega)
  have l : s≤r := by
    have w : s=(panel p).tap k := b.anchor z
    have i : r=(panel p).tap j := f.anchor e
    rw [w,i]
    rcases Nat.eq_or_lt_of_le q with t|t
    · rw [t];exact Int.le_refl _
    exact Int.le_of_lt ((panel p).decreasing t)
  have z' : ForwardDuet.Ready p L ⟨a.time,r⟩ a.scene := ⟨g,_,f⟩
  exact ⟨s,b,(z'.coast b v l).1⟩

theorem installed (p : Program) (w : Word) :
    let d := (data p).length
    let x := (code p).row w
    let on := Live p (rows d x) (launch 0 w)
    Follows (launch 0 w) d (chase d) on ∧ on (start d x) := by
  have h (k : Nat) :
      rows (data p).length ((code p).row w) k=(panel p).stream (launch 0 w+k) := by
    rw [rows,Queue.encoded]
    exact (panel p).clock (launch 0 w) k
  obtain ⟨s,f⟩ := high h (t:=1) (by omega)
  refine ⟨follows h,s,f,⟨0,f.high.1,?_⟩⟩
  funext i
  simp [start,entry,rows,ForwardDelay.view,ForwardPulse.rail,Ruler.origin]

end Rule30.ForwardBounce
