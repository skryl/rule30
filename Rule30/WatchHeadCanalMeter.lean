import Rule30.WatchHeadCanalSafe

/-! A stationary two-command receiver on the period-thirteen
medium. Every displayed bit is an ordinary cell. The write
operand at site 5 is sampled only on the singleton command. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
open Packet

def bits (present pair head tail : Bool) : List Bool :=
  if present then (if pair then [head,tail] else [head]) else []

def tape (x : Row) := bits (x (-13)) (x (-12)) (x (-7)) (x (-2))
def operand (x : Row) := x 5
def wait (x : Row) := if x (-12) then 7 else 19

def update (x : Row) : List Bool :=
  (tape x).tail ++ (if !x (-12) && (tape x).headD false then [true,operand x] else [])

def Command (y : Nat → Row) (t : Nat) :=
  tape (y (t+wait (y t)))=update (y t)

def Single (x : Row) (b : Bool) := tape x=[b] ∧ wait x=19
def Pair (x : Row) (b : Bool) := tape x=[true,b] ∧ wait x=7

def Lap (y : Nat → Row) (j : Nat) :=
  Single (y (26*j)) true ∧ operand (y (26*j))=true ∧
    Pair (y (26*j+19)) true ∧ Single (y (26*j+26)) true

def Drain (y : Nat → Row) (t : Nat) :=
  Single (y t) true ∧ operand (y t)=false ∧ Pair (y (t+19)) false ∧
    Single (y (t+26)) false ∧ tape (y (t+45))=[]

def beat (t : Nat) := ground (12+t) 26
def alarm (y : Nat → Row) (t : Nat) :=
  1≤t ∧ y (t-1) (-26)=false ∧ y t (-26)=false
def Break (y : Nat → Row) (t : Nat) :=
  (∀i<t,y i (-26)=beat i) ∧ y t (-26)=false ∧ beat t=true ∧
    alarm y t ∧ ∀i<t,¬alarm y i

def Waiting (y : Nat → Row) (j : Nat) :=
  (∀k<j,Lap y k) ∧ ∀i<26*j,y i (-26)=beat i

def Active (y : Nat → Row) :=
  (∀k,Lap y k) ∧ (∀i,y i (-26)=beat i) ∧ ∀i,¬alarm y i

def Released (y : Nat → Row) (j : Nat) :=
  Waiting y j ∧ Drain y (26*j) ∧ Break y (26*j+73)

def frame (b : Bool) := if b then 0x33 else 0x23
def Ready (x : Row) (b : Bool) := Lower x 0 12 ∧ Has x 1 7 (frame b)
def storage (b : Bool) := if b then 0x5e7ede719c else 0x1e7ede719c
def Stored (x : Row) (b : Bool) := Lower x (-41) 6 ∧ Has x (-40) 39 (storage b)

variable {x : Row} {y : Nat → Row} {t j : Nat} {b : Bool}

private theorem single (a : Single (y t) true)
    (d : Pair (y (t+19)) (operand (y t))) : Command y t := by
  have g : y t (-12)=false := by
    have h := a.2
    unfold wait at h
    split at h
    · contradiction
    simp_all
  rw [Command,a.2,d.1,update,a.1,g]
  rfl

private theorem pair (a : Pair (y t) b) (d : Single (y (t+7)) b) : Command y t := by
  have g : y t (-12)=true := by
    have h := a.2
    unfold wait at h
    split at h
    · assumption
    contradiction
  rw [Command,a.2,d.1,update,a.1,g]
  rfl

theorem Lap.commands (a : Lap y j) : Command y (26*j) ∧ Command y (26*j+19) :=
  ⟨single a.1 (by rw [a.2.1];exact a.2.2.1),
   pair a.2.2.1 (by rw [Nat.add_assoc];exact a.2.2.2)⟩

theorem Drain.commands (a : Drain y t) :
    Command y t ∧ Command y (t+19) ∧ Command y (t+26) := by
  obtain ⟨s,e,d,q,r⟩ := a
  refine ⟨single s (by rw [e];exact d),pair d (by rw [Nat.add_assoc];exact q),?_⟩
  rw [Command,q.2,Nat.add_assoc,r,update,q.1]
  simp

theorem dormant (h : ∀i≤t,y i (-26)=beat i) : ¬alarm y t := by
  rintro ⟨l,a,c⟩
  rw [h _ (by omega)] at a c
  have q : ∀i : Fin 13, ¬(beat i.val=false ∧ beat (i.val+1)=false) := by decide +kernel
  have p := q ⟨(t-1)%13,by omega⟩
  simp only [beat,ground,field,show (12+(t-1)%13)%13=(12+(t-1))%13 by omega,
    show (12+((t-1)%13+1))%13=(12+t)%13 by omega] at p
  exact p ⟨a,c⟩

theorem period (j t : Nat) : beat (26*j+t)=beat t := by
  unfold beat ground field
  rw [show (12+(26*j+t))%13=(12+t)%13 by omega]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Meter
