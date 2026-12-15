import Rule30.WatchHeadCanalChimeResult

/-! At tick 138 change one point of the ray carrying the initial
writer. The 170-tick output then differs at fifteen places. Only
one of those is a data tap. Restore just that tap in another
copy. These two interventions never act on the original sample. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Repair

def earlyField : Nat := 0x6b0cef36620a90b2e5ea5b5b6d3b97c9671669bc09e38
def revisedField : Nat := 0x6b4cafbefeaea87ccc7c76d4b0ef2015f4b38aa2801055a2157e6
def interrupted := flip (run (board 0 true) 138) 171
def after := run interrupted 32
def revised (w : Input) :=
  put (put (put (put revisedField 200 w.1) 199 w.2.1) 197 w.2.2.1) 194 w.2.2.2
def chosen (w : Input) := assign 0 w after
def lost : Input := (false,true,false,false)
def movie (w : Input) (t : Nat) :=
  if t<138 then run (board 0 true) t
  else if t<170 then run interrupted (t-138)
  else run (chosen w) (t-170)

set_option maxRecDepth 16000
set_option maxHeartbeats 25000000
set_option Elab.async false

theorem early : run (board 0 true) 138=lay 0 138 earlyField := by
  have h : inspect (fun _ x => x==earlyField) 138 0 (seed true)=true := by decide +kernel
  obtain ⟨_,z,e,r⟩ := inspected h 0
  rw [beq_iff_eq] at e
  rwa [e] at r

theorem mid :
    trace interrupted 0 138 32 ∧ after=lay 0 170 revisedField := by
  have h : inspect (fun _ x => x==revisedField) 32 138 (earlyField ^^^2^170)=true := by
    decide +kernel
  obtain ⟨a,z,e,r⟩ := inspected h 0
  rw [beq_iff_eq] at e
  rw [e] at r
  rw [after,interrupted,early,show (171:Int)=0+1+↑(170:Nat) by decide,complement]
  exact ⟨a,r⟩

theorem loaded (w : Input) : chosen w=lay 0 170 (revised w) := by
  rw [chosen,assign,mid.2,
    show site 0+201=0+1+↑(200:Nat) by decide,set,
    show site 0+200=0+1+↑(199:Nat) by decide,set,
    show site 0+198=0+1+↑(197:Nat) by decide,set,
    show site 0+195=0+1+↑(194:Nat) by decide,set]
  rfl

theorem missing : pins 0 after=lost ∧ chosen lost=after := by
  rw [loaded,mid.2]
  constructor
  · rw [pins,show site 0+201=0+1+↑(200:Nat) by decide,upper,
      show site 0+200=0+1+↑(199:Nat) by decide,upper,
      show site 0+198=0+1+↑(197:Nat) by decide,upper,
      show site 0+195=0+1+↑(194:Nat) by decide,upper]
    decide +kernel
  rw [show revised lost=revisedField by decide +kernel]

theorem restore : chosen key=flip after 198 := by
  rw [loaded,mid.2,show (198:Int)=0+1+↑(197:Nat) by decide,complement,
    show revised key=revisedField ^^^ 2^197 by decide +kernel]

theorem offTable (w : Input) :
    w=key ∨ inspect sleeps (806-170) 170 (revised w)=true := by
  rcases w with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel

theorem off (w : Input) (h : w≠key) : Off (chosen w) 0 := by
  rw [loaded]
  exact silent ((offTable w).resolve_left h) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Chime.Repair
