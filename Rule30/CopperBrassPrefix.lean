import Rule30.CopperBrassTile

/-! The finite aligned tile language determines the complete west. Conversely any ultimately periodic pulse stream admits a supply with periodic exterior. -/
namespace Rule30.Copper.Brass
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}
open HiddenTile.Holly (Held width data batch)
open HiddenTile.Holly.Home.Nine (place placed)
open Routing.Op (LeftEq)
open HiddenTile.Birch (Exterior)
open Alto hiding step
open Track.Post
variable {u v' : Nat → Bool} {m : Meter.Slot} {x y : Row}

def follows (x : Row) (u : Nat → Bool) (k : Nat) := ∀n,n<k → tile (frame x n) (u n)

theorem cut (h : follows x u k) (n : Nat) (a : Int) (r : a<0)
    (l : -a≤524288*↑(k-n)) :
    frame x n a=Alto.stock (later u n) a := by
  generalize e : k-n=d at l
  induction d generalizing a n with
  | zero => omega
  | succ d ih =>
    have g := next (h n (by omega))
    have z : run (frame x n) 524288=frame x (n+1) := by
      rw [frame,frame,Nat.mul_succ,run_add]
    rw [g _ r,z,Alto.fixed _ _ r,step_tail,show later u n 0=u n from rfl]
    apply load_same _ r
    intro j p q
    exact ih _ _ q (by omega) (by omega)

theorem west (h : traceOK x u) : LeftEq x (Alto.stock u) := by
  intro i l
  have a := cut (k:=(-i).toNat) (fun n _ => h n) 0 i l (by omega)
  rw [zero_tail] at a
  exact a

theorem characterization : traceOK x u ↔ ∃s,Alto.ready x u s := by
  constructor
  · intro h
    obtain ⟨s,g⟩ := (h 0).1
    exact ⟨s,west h,g⟩
  rintro ⟨s,g⟩
  exact presents g

theorem isolated (a : traceOK x u) (b : traceOK y v') (f : LeftEq x y) : u=v' := by
  obtain ⟨s,g⟩ := characterization.mp a
  obtain ⟨t,h⟩ := characterization.mp b
  exact Alto.separate g h f

def repeats (u : Nat → Bool) (a p : Nat) := ∀k,a≤k → u (k+p)=u k

theorem periodic (g : traceOK x u) (h : repeats u i j) (l : 0<j) :
    ∃a d,0<d ∧ Exterior x a d := by
  obtain ⟨_,b⟩ := characterization.mp g
  obtain ⟨_,z⟩ := returns b (i+j)
  obtain ⟨_,w⟩ := returns b i
  have e : later u (i+j)=later u i := by
    funext n
    rw [later,later,show i+j+n=i+n+j by omega]
    exact h _ (by omega)
  have c (r : Int) (a : r≤ -(↑(524288*(i+j)):Int)-1) :
      Diagonal.Packets.Ground.right x (524288*(i+j)) r=
        Diagonal.Packets.Ground.right x (524288*i) (r+↑(524288*j)) := by
    change frame x (i+j) (r+↑(524288*(i+j)))=
      frame x i (r+↑(524288*j)+↑(524288*i))
    rw [z.base _ (by omega),w.base _ (by omega),e,
      show r+↑(524288*j)+↑(524288*i)=r+↑(524288*(i+j)) by omega]
  have f := Diagonal.Packets.Spatial.determines (d:=524288*j) (by omega)
    (t:=524288*(i+j)) (s:=524288*i) (by omega) c
  obtain ⟨a,d,l,_,v⟩ := f.repeats
  refine ⟨524288*(i+j)+a,d,l,?_⟩
  apply Seam.back
  exact fun t q => v t (by omega)

theorem idleExterior : ∃a d,0<d ∧ Exterior (Alto.seed (fun _ => false)) a d :=
  periodic (i:=0) (j:=1) (presents (begins _)) (fun _ _ => rfl) (by decide)

end Rule30.Copper.Brass
