import Rule30.WatchVaultFlip
import Rule30.WatchVaultReturn

/-!
One comparison at any positive AND changes the result stored after
524 ticks. With a repeated true mask it reverses every later result,
independently of the waiting length.
-/
namespace Rule30.Watched.Control.Motion.Vault

open Store FeedRail

def invert (delay : Nat) : Cmd := ⟨delay,true⟩

theorem iteration (s : Slot) (d n : Nat) :
    (state [invert d] s n).bit=(s.bit ^^ decide (n%2=1)) := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    rw [state,compute,compute,Cmd.next_bit,ih,invert]
    rcases show n%2=0 ∨ n%2=1 by omega with h|h
    · simp [h,show (n+1)%2=1 by omega]
    simp [h,show (n+1)%2=0 by omega]

theorem alternating (d n extra : Nat) (b : Bool) :
    let c := invert d
    let z := looping c (encode b extra)
    Record (frame z (n*c.ticks) (n*c.span)) c (b ^^ decide (n%2=1)) := by
  have a := each (encoded b extra).1 (invert d) n
  rw [iteration,(encoded b extra).2] at a
  exact a

theorem restarted {s : Slot} {x : Nat} (h : s.pattern.has x) (c : Cmd) :
    let y := result c.code x
    (c.next s).pattern.has y ∧
      frame (looping c x) c.ticks c.span=looping c y := by
  have p : 0<travel [c] := (bounded _).2.2 (by simp)
  have f : program [c]=c.code := by simp [program]
  obtain ⟨a,b⟩ := c.execute s h
  have z := Loop.restore (cs:=program [c]) (x:=x) p (by rw [f];exact a)
  rw [f,c.size.1,c.size.2] at z
  dsimp only [looping,forever,frame]
  rw [f]
  exact ⟨b,z⟩

theorem loop_source (x : Nat) (c : Cmd) :
    looping c x=source c.code (Loop.loop (program [c])) x := by
  have p : 0<travel [c] := (bounded _).2.2 (by simp)
  have k := Loop.close (cs:=program [c]) p
  rw [show program [c]=c.code by simp [program]] at k
  rw [source,looping,forever,Loop.source,show program [c]=c.code by simp [program],k]

theorem lasting {s : Slot} {x : Nat} (h : s.pattern.has x)
    (positive : s.bit=true) (d n : Nat) :
    let c := invert d
    let z := looping c x
    let a := frame z (30*c.increments+224) (12*c.increments+72)
    let y := Watched.flip a 36
    a 36=true ∧ frame y 150 60 36=false ∧
    Record (frame z (c.ticks+n*c.ticks) (c.span+n*c.span)) c (decide (n%2=1)) ∧
    Record (frame y (524+n*c.ticks) (192+n*c.span)) c (!(decide (n%2=1))) := by
  let c := invert d
  have k := writing h c (by rw [positive];rfl) (Loop.loop (program [c]))
  rw [←loop_source] at k
  obtain ⟨u,v,_,x',h',q⟩ := k
  obtain ⟨f,g⟩ := restarted h c
  have A := each f c n
  have B := each h' c n
  rw [iteration,Cmd.next_bit,positive] at A
  rw [iteration] at B
  dsimp only
  refine ⟨u,v,?_,?_⟩
  · rw [←frames,g]
    simpa [c,invert] using A
  rw [←frames,q]
  simpa [looping,forever,Loop.source,Slot.bit] using B

theorem hidden_switch {x : Nat} (h : View.low.pattern.has x) (d : Nat) (p : Rail) :
    let c := invert d
    let z := source stroke (compile c.code p) x
    let y := Watched.flip z 51
    z 4=y 4 ∧ z 36=y 36 ∧ z 47=y 47 ∧
    Record (frame z 374 132) c true ∧ Record (frame y 374 132) c false := by
  obtain ⟨a,b⟩ := View.written .low h
  obtain ⟨u,v⟩ := View.written .switched (switch h)
  have e : width stroke=132 ∧ time stroke=374 := by decide +kernel
  dsimp only
  refine ⟨by simp [Watched.flip],by simp [Watched.flip],by simp [Watched.flip],?_,?_⟩
  · rw [←e.1,←e.2,depart a]
    exact record b _ p
  rw [source,alternate,←e.1,←e.2]
  have k := depart u (compile (invert d).code p)
  rw [source] at k
  rw [k]
  exact record v _ p

theorem one_shot (d extra : Nat) :
    let c := invert d
    let m := finish [c] []
    let z := readout [c] [] (encode false extra) []
    First z (arrival [c] []+1) ∧
    ¬alarm.eventually (Watched.flip z (↑(origin m)+47)) := by
  let c := invert d
  have a := accepts (encoded false extra).1 [c]
  have b := accepts (encoded true extra).1 [c]
  rw [compute,compute,Cmd.next_bit] at a b
  dsimp only
  refine ⟨a,?_⟩
  rw [readout,full,load,start,←shifts,←origin,Fifteen.Relay.Flip.translated,input]
  rw [readout,full,load,start,←shifts] at b
  exact b

end Rule30.Watched.Control.Motion.Vault
