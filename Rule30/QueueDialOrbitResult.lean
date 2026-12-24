import Rule30.QueueDialOrbitPath

/-! A single translated one on blanks feeds a stationary external
reader. One front reflector persists. Each temporary rear echo is
triggered by physical packets, leaving no rear width between writes.
The external network, its timing and its growing spatial extent
are essential hypotheses. This is a scheduled observation result. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
open Pulse (Word)
open Gong (release)
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 650000

local notation "flow" => HiddenTile.Ivy.Fifo.line
local notation "root" => Beacon.code.row []

/-- The same initial checkerboard works for every input.
All other even launch sites stay outside the left light cone. -/
theorem checkerboard (w : Word) (i : Int) :
    (-↑(body w)≤i ∧ i%2=0) ↔ ∃a : Nat,i=2*(a:Int)-↑(body w) := by
  have := twice w
  constructor
  · exact fun _ => ⟨(i+↑(body w)).toNat/2,by omega⟩
  rintro ⟨a,rfl⟩;omega

theorem outside (w : Word) (i : Int) (h : i< -↑(body w)) (t : Nat) :
    run (code.row w) t (i-↑t)=false ∧ run (code.row w) t (i-↑t-1)=false := by
  rw [prepared,Beacon.field,Beacon.field,Nat.sub_self,Nat.zero_add]
  exact ⟨(Pin.west _).2 _ (by omega),(Pin.west _).2 _ (by omega)⟩

theorem haltBits (z : PairBits) : answer z=none ↔ z=(false,true) := by
  obtain ⟨a,b⟩ := z
  cases a <;> cases b <;> decide

variable (p : CTS.Program)

def report (x : Row) (n u : Nat) :=
  ∃d t a,(run x d 0 && !Kite.last x d)=true ∧
    path p (localRow x d) d n t a ∧ u=d+6*t ∧ relay x d u 0=some (false,true)

def halts (x : Row) := ∃n u,report p x n u

variable (w : Word)

theorem reception (t : Nat) (g : body w≤t) :
    relay (code.row w) (body w) (body w+6*t) 0=some (packet root t) := by
  rw [receipt _ _ _ g,centered]

theorem exact (n u : Nat) :
    report p (code.row w) n u ↔
    (∀i<n,flow p w i≠[]) ∧ flow p w n=[] ∧ u=body w+6*(2^(3*n)*2) := by
  simp only [report,Kite.triggered,starts]
  constructor
  · rintro ⟨d,t,a,rfl,h,rfl,f⟩
    rw [centered] at h
    obtain ⟨l,g⟩ := sound p w n t a h
    rw [reception w t (active _ _ _ _ _ _ h).2.2,Option.some.injEq,←haltBits,g,decode,
      List.head?_eq_none_iff] at f
    exact ⟨l,f,by rw [g,f];rfl⟩
  rintro ⟨l,f,rfl⟩
  obtain ⟨t,a,h⟩ := reaches p w n l
  have g := (sound p w n t a h).2
  refine ⟨_,t,a,rfl,by rw [centered];exact h,by rw [g,f];rfl,?_⟩
  have k : t=2^(3*n)*2 := by rw [g,f];rfl
  rw [←k,reception w t (active _ _ _ _ _ _ h).2.2,Option.some.injEq,←haltBits,g,decode,f];rfl

theorem unique {n u m v : Nat} (g : report p (code.row w) n u)
    (h : report p (code.row w) m v) : n=m ∧ u=v := by
  obtain ⟨l,e,rfl⟩ := (exact ..).mp g
  obtain ⟨a,f,rfl⟩ := (exact ..).mp h
  have z : n=m := Nat.le_antisymm (Nat.le_of_not_gt (fun i => l m i f))
    (Nat.le_of_not_gt (fun i => a n i e))
  subst m;exact ⟨rfl,rfl⟩

theorem agrees : halts p (code.row w) ↔ Pin.halts p w := by
  constructor
  · rintro ⟨n,u,g⟩
    exact Pin.byEmpty p w n ((exact ..).mp g).2.1
  rintro ⟨t,n,g⟩
  obtain ⟨l,f,_⟩ := (Pin.exactReport p w n t).mp g
  exact ⟨n,_,(exact ..).mpr ⟨l,f,rfl⟩⟩

theorem fixed (a : Two.CM.Table) (s : Two.CM.State) :
    halts Penta.Fixed.source (code.row (Penta.CM.input a s)) ↔ Two.CM.Terminates a s :=
  (agrees ..).trans (Pin.fixed a s)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Orbit
