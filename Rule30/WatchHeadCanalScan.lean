import Rule30.WatchHeadCanalVacancy

/-! The clock for the first complete generation is a sum over
the original input, with one outgoing address counter. It carries
no queue, marked instruction or generated head value. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Scan
open Compass.Pulse (Word)
open CTS (Program Config)
variable (p : Program)

/-- j indexes the current input symbol and d the next unused address. -/
def span : Nat → Nat → Word → Nat
  | _,_,[] => 0
  | j,d,a::w =>
    let u := production p j a
    skip j a+2^d*body u+span (j+3) (d+3*u.length) w

/-- Reference words for the proof only. -/
def emitted : Nat → Word → Word
  | _,[] => []
  | j,a::w => production p j a++emitted (j+3) w

def state (j : Nat) (w : Word) : Config p := ⟨phase p j,w⟩

theorem start (w : Word) : state p 0 w=CTS.initial p w := by
  have e : phase p 0=⟨0,p.positive⟩ := Fin.ext (by simp [phase])
  rw [state,CTS.initial,e]

theorem advance (j : Nat) (a : Bool) (w : Word) :
    CTS.next (state p j (a::w))=state p (j+3) (w++production p j a) := by
  have e : (⟨((phase p j).val+1)%p.size,Nat.mod_lt _ p.positive⟩ : Fin p.size)=
      phase p (j+3) := Fin.ext (rotation p j)
  cases a <;> simp [state,CTS.next,e,production]

theorem consume (j : Nat) (a : Bool) (w v : Word) :
    CTS.next (state p j ((a::w)++v))=state p (j+3) (w++(v++production p j a)) := by
  rw [List.cons_append,advance,List.append_assoc]

theorem endAddress (j : Nat) (a : Bool) (w : Word) : limit j (a::w)=limit (j+3) w := by
  simp [limit]
  omega

theorem reached (j : Nat) (w v : Word) :
    iterateSource CTS.next (state p j (w++v)) w.length=
      state p (limit j w) (v++emitted p j w) := by
  induction w generalizing j v with
  | nil => simp [emitted,iterateSource,limit]
  | cons a w ih =>
    rw [List.length_cons,iterateSource,consume,ih,emitted,endAddress,List.append_assoc]

theorem shift (j : Nat) (a : Bool) (w v : Word) :
    span p j (limit j ((a::w)++v)) (a::w)=cost p j a (w++v)+
      span p (j+3) (limit (j+3) (w++(v++production p j a))) w := by
  rw [List.cons_append,endAddress,span,cost]
  have e : limit (j+3) (w++v)+3*(production p j a).length=
      limit (j+3) (w++(v++production p j a)) := by simp [limit];omega
  rw [e]

theorem runLength (j : Nat) (w v : Word) :
    launch j (w++v)+span p j (limit j (w++v)) w=
      launch (limit j w) (v++emitted p j w) := by
  induction w generalizing j v with
  | nil => simp [span,emitted,limit]
  | cons a w ih =>
    rw [shift,List.cons_append,←Nat.add_assoc,(Queue.crossed p j a (w++v)).2,List.append_assoc,
      ih,endAddress,emitted,List.append_assoc]

def duration (w : Word) := span p 0 (3*w.length) w
def result (w : Word) := iterateSource CTS.next (CTS.initial p w) w.length

theorem finish (w : Word) : result p w=state p (3*w.length) (emitted p 0 w) := by
  have q := reached p 0 w []
  simpa only [List.append_nil,List.nil_append,start,show limit 0 w=3*w.length by simp [limit]]
    using q

theorem timing (w : Word) :
    launch 0 w+duration p w=launch (3*w.length) (result p w).tape := by
  rw [finish,duration]
  have q := runLength p 0 w []
  simpa only [List.append_nil,List.nil_append,show limit 0 w=3*w.length by simp [limit]]
    using q

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Latch.Scan
