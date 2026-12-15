import Rule30.ForwardBellRate

/-!
The walker adds a fixed amount during every tick of the scan.
For the final strict record it makes the same movement on west
ticks and a different one on east ticks. Its next return to the
origin selects the new opening, with no numeric deadline.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Route
open ForwardLocal (Steps steps Home)
open ForwardTandem (Film)
open Plan (Target)
open Duet (Slot)

def Trip (v m : Nat) (a b c : Position) (x : Int) (t : Nat) :=
  ∃ y z, Steps v x (now b-now a+(c.h-b.h)) y ∧
    Steps ((v:Int)-m) y (32*(c.t-b.t)) z ∧ Home v (now c) z (32*t)

variable {v m t u : Nat} {a b c : Position} {x : Int}

theorem Trip.unique (f : Trip v m a b c x t) (g : Trip v m a b c x u) : t=u := by
  obtain ⟨_,_,h,i,j⟩ := f
  obtain ⟨_,_,h',i',j'⟩ := g
  obtain rfl := h.exact.trans h'.exact.symm
  obtain rfl := i.exact.trans i'.exact.symm
  have := j.unique j'
  omega

theorem trip (p : 0<v) (d : now a≤now b) (l : b.h≤c.h) (r : b.t<c.t)
    (g : now c≤32*t) (e : m*(32*(c.t-b.t))=v*(32*(t-a.t))) :
    Trip v m a b c (↑v*a.h) t := by
  refine ⟨_,_,steps _ _ _,steps _ _ _,home (Int.ofNat_pos.mpr p) g ?_⟩
  rw [Int.sub_mul]
  have q := congrArg Int.ofNat e
  change (↑(m*_) : Int)=↑(v*_) at q
  rw [Int.ofNat_mul,Int.ofNat_mul] at q
  have s : (a.h:Int)+↑(now b-now a+(c.h-b.h))+↑(32*(c.t-b.t))+
      (↑(32*t)-(now c:Int))=↑(32*(t-a.t)) := by
    unfold now at *
    omega
  have y := congrArg (fun x : Int => (v:Int)*x) s
  dsimp only at y
  rw [Int.mul_add,Int.mul_add,Int.mul_add] at y
  omega

def Write (L : Film) (z : Nat) (i : Slot p) (bit : Bool) (a : Position)
    (x : Int) (t : Nat) :=
  ∃ e b c r, Scan L z i a e b ∧ probe L b c r ∧
    Trip (rate z) (e.speed z (data L i a).isNone bit) a b c x t

variable {L : Film} {z : Nat} {p : Target} {i : Slot p} {bit : Bool}

theorem Write.unique (f : Write L z i bit a x t) (g : Write L z i bit a x u) :
    t=u := by
  obtain ⟨_,_,_,_,h,j,k⟩ := f
  obtain ⟨_,_,_,_,h',j',k'⟩ := g
  obtain ⟨rfl,rfl⟩ := h.unique h'
  obtain rfl := (probe_unique j j').1
  exact k.unique k'

end Rule30.Rotor.Front.Pair.Compass.Bell.Route
