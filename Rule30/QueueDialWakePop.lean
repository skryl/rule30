import Rule30.QueueDialWakeWindow

/-! During the search, the head stays on one logical diagonal.
After contact, the pulses from the old position reach the new one
with exactly the same delay as the search. The echo and any extra
low wait therefore use only small counts of the same pulse train. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
open Pulse (Word)
open Ruler (frame)
local notation "unitClock" => Portico.unit
local notation "flow" => HiddenTile.Ivy.Fifo.line
set_option Elab.async false
set_option maxRecDepth 3600
set_option maxHeartbeats 500000

variable (p : CTS.Program) (w : Word)

def pop (s m : Nat) (old : Option Bool) (r : Nat) (c : Bool) (j d : Nat) :=
  ∃u v t,window p w s m old r u ∧
    encounter p w (s+u) (m/2) j ∧
    wait p w m (s+u) (factor old*2) v ∧
    c=(!localBit p w (s+u+v) j) ∧
    wait p w m (s+u+v) (factor old*(if c then 0 else 1)) t ∧ d=u+v+t

theorem popped (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v)
    (c : Bool) (j d : Nat) :
    pop p w (Gauge.age p w n) (mark p w n) (last p w n) (Gauge.rear p w n) c j d ↔
      c=b ∧ j=point p w n ∧ d=Gauge.front p w n*(10-2*b.toNat) := by
  let h := Gauge.front p w n
  let s := Gauge.age p w n
  have f : flow p w n≠[] := by rw [e];simp
  have u : s+h*4+h*4=s+h*8 := by omega
  have a : window p w s (mark p w n) (last p w n) (Gauge.rear p w n) (h*4) :=
    (allowed p w n _).mpr ⟨f,rfl⟩
  have len : h*4+h*4+h*(2*(if b then 0 else 1))=h*(10-2*b.toNat) := by
    cases b <;> simp <;> omega
  constructor
  · rintro ⟨x,y,t,g,r,k,q,l,rfl⟩
    have h₁ : x=h*4 := ((allowed p w n x).mp g).2
    subst x
    have h₂ : y=h*4 := (stroke p w n 2 2 y).mp k
    subst y
    have h₃ := (inherited p w n j b v e).mp r
    subst j
    rw [show Gauge.age p w n+h*4+h*4=Gauge.age p w n+Gauge.front p w n*8 from u] at q l
    rw [answer p w n b v e] at q
    subst c
    have h₄ := (stroke p w n 4 (if b then 0 else 1) t).mp l
    subst t
    exact ⟨rfl,rfl,len⟩
  rintro ⟨h₁,h₂,h₃⟩
  subst c j d
  refine ⟨h*4,h*4,h*(2*(if b then 0 else 1)),a,(inherited p w n _ b v e).mpr rfl,
    (stroke p w n 2 2 _).mpr rfl,?_,?_,len.symm⟩
  · rw [show Gauge.age p w n+h*4+h*4=Gauge.age p w n+Gauge.front p w n*8 from u]
    exact (answer p w n b v e).symm
  rw [show Gauge.age p w n+h*4+h*4=Gauge.age p w n+Gauge.front p w n*8 from u]
  exact (stroke p w n 4 (if b then 0 else 1) _).mpr rfl

def step (s m : Nat) (old : Option Bool) (r : Nat) (rule : Word)
    (d j : Nat) (c : Bool) (r' : Nat) :=
  ∃u v,pop p w s m old r c j u ∧ Gauge.push r (if c then rule else []) v r' ∧ d=u+v

theorem advance (n : Nat) (b : Bool) (v : Word) (e : flow p w n=b::v)
    (d j : Nat) (c : Bool) (r' : Nat) :
    step p w (Gauge.age p w n) (mark p w n) (last p w n) (Gauge.rear p w n)
      (p.rules (Cursor.slot p n)) d j c r' ↔
      Gauge.age p w n+d=Gauge.age p w (n+1) ∧ j=point p w n ∧ c=b ∧ r'=Gauge.rear p w (n+1) := by
  let h := Gauge.front p w n
  let a := h*(10-2*b.toNat)
  let r := Gauge.rear p w n
  let word := production p (3*n) b
  have q : Gauge.rank p w (n+1)=Gauge.rank p w n+3 := by unfold Gauge.rank;omega
  have y := ForwardLoom.Spur.Walker.symbols p w n b v e
  have g : Gauge.age p w n+a=Gong.release (Gauge.rank p w n+3) v := by
    rw [Gauge.age,e];exact Gauge.gap ..
  have s : r=2^(Gauge.rank p w n+3+3*v.length) := by
    unfold r
    rw [Gauge.rear,e,List.length_cons,show Gauge.rank p w n+3*(v.length+1)=
      Gauge.rank p w n+3+3*v.length by omega]
  have t (u : Nat) : Gauge.push r word u r' ↔
      Gauge.age p w n+(a+u)=Gauge.age p w (n+1) ∧ r'=Gauge.rear p w (n+1) := by
    rw [s,Gauge.extended,←Nat.add_assoc,g,Gauge.age,Gauge.rear,q,y]
  rw [step,Cursor.position]
  constructor
  · rintro ⟨u,x,f,l,rfl⟩
    obtain ⟨rfl,rfl,k⟩ := (popped p w n b v e _ _ _).mp f
    subst u
    have z := (t x).mp l
    exact ⟨z.1,rfl,rfl,z.2⟩
  rintro ⟨u,rfl,rfl,k⟩
  have h' : a≤d := by
    apply Nat.le_of_add_le_add_left (a:=Gauge.age p w n)
    rw [g,u,Gauge.age,q,y,Gong.release,Gong.release]
    exact Nat.mul_le_mul_left _ (by rw [Queue.append];omega)
  obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le h'
  exact ⟨a,x,(popped p w n _ _ e _ _ _).mpr ⟨rfl,rfl,rfl⟩,(t x).mpr ⟨u,k⟩,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Wake
