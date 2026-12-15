import Rule30.WatchHeadCanalAnthemNatural

/-! Arrival at arbitrary positive distance. A single passing
delivery is the first nonidle sample. It encodes all six input
and data readings in one receiver cell. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
open Prime (idle prime request)
open Prime.Wire (atRest cold)
open Packet

def date (n : Nat) := 1421+129*n
def receive (n : Nat) (u : Choices) := path n u (date n)

variable (n : Nat) (u : Choices)

theorem after (j : Nat) : path n u (date n+j)=run (receive n u) j := by
  rw [receive,path,if_neg (by unfold date;omega),if_neg (by unfold date;omega),
    if_neg (by unfold date;omega),path,if_neg (by unfold date;omega),
    if_neg (by unfold date;omega),if_neg (by unfold date;omega),←run_add,
    show date n-254+j=date n+j-254 by unfold date;omega]

theorem delivery (d : 0<n) :
    Prime.contact (receive n allHigh) 0 ∧ Prime.packet 0 (receive n allHigh)=prime ∧
    Prime.packet 0 (path n allHigh (date n+13))=request := by
  rw [receive,genuine]
  have a := (Prime.route (packet n).2 (n-1)).2
  rw [show Prime.receiver (site n) (n-1)=0 by unfold Prime.receiver site;omega,
    show Prime.test 1441 (n-1)=date n by unfold Prime.test date;omega] at a
  exact a

theorem coldAt (d : 0<n) (l : u≠allHigh) : cold (receive n u) := by
  have p := Fork.westward (stays n u l (date n)) (n-1)
  rw [show site n-41*↑(n-1:Nat)=41 by unfold site;omega] at p
  have e : Lower (receive n u) 41 3 := p.phase (by unfold date;omega)
  have h : ∀i : Fin 16,(0x397b:Nat).testBit i.val=ground 3 (40-i.val) := by decide +kernel
  refine ⟨e.west,?_⟩
  intro i q
  rw [show (1:Int)+↑i=41-↑(40-i:Nat) by omega,e]
  exact h ⟨i,q⟩

theorem untouched (d : 0<n) (t : Nat) (l : t<date n ∨ u≠allHigh) (e : (t+n)%13=4) :
    Prime.packet 0 (path n u t)=idle := by
  by_cases z : u=allHigh
  · rw [z,genuine]
    have lt := l.resolve_right (fun g => g z)
    have a := Prime.Wire.precedes (packet n).1 (packet n).2 (n-1) (t:=t)
      (by unfold date Prime.test at *;omega) (by omega)
    rwa [show Prime.receiver (site n) (n-1)=0 by unfold Prime.receiver site;omega] at a
  have p := Fork.westward (stays n u z t) (n-1)
  rw [show site n-41*↑(n-1:Nat)=0+41 by unfold site;omega] at p
  exact atRest (p.phase (by omega))

theorem signal (d : 0<n) :
    let y := receive n u
    Prime.packet 0 y=(if u=allHigh then prime else idle) ∧
    Prime.accepts (Prime.packet 0 y)=true ∧ (y 6=false ↔ u=allHigh) := by
  have h : Prime.packet 0 (receive n u)=(if u=allHigh then prime else idle) := by
    split
    · rename_i e
      rw [e];exact (delivery n d).2.1
    rename_i l
    exact untouched n u d _ (Or.inr l) (by unfold date;omega)
  have v := congrArg (fun p => p.2.2.1) h
  change receive n u 6=_ at v
  dsimp only
  refine ⟨h,?_⟩
  rw [h,v]
  split <;> simp_all [prime,idle,Prime.accepts,Watched.Control.Seven.Edge.Sound.Port.permit]

def send (v : Bool) := trial (receive n u) 6 v

theorem high (d : 0<n) : Off (send n u true) 0 := by
  by_cases h : u=allHigh
  · rw [h]
    exact Prime.Wire.fixedOff (delivery n d).1
  have a : receive n u 6=true := by
    cases z : receive n u 6
    · exact False.elim (h ((signal n u d).2.2.mp z))
    rfl
  rw [send,←a,identity,receive,path,if_neg (by unfold date;omega),
    if_neg (by unfold date;omega),if_neg (by unfold date;omega)]
  intro j k
  have f := (reject n u h).1 (n+j) (date n-254+k)
  rw [run_add,show site n-41*↑(n+j:Nat)=0-41*↑j by unfold site;omega] at f
  exact f

theorem low (d : 0<n) : First (send n u false) 0 20 := by
  by_cases h : u=allHigh
  · rw [h,send,←(signal n allHigh d).2.2.mpr rfl,identity]
    have a := delivery n d
    have g : First (Prime.edit 0 prime (receive n allHigh)) 0 20 :=
      Prime.response prime a.1
    rwa [Prime.unchanged a.2.1] at g
  exact Prime.Wire.fixedOn (coldAt n u d h)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Anthem
