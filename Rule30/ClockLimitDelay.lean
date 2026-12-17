import Rule30.ClockLimitPrefix

/-!
The actual duration of each prefix and a local causal test. A single
change at the last turn of the prefix advances its pulse to the date
for any desired smaller prefix count. Every remaining operation then
runs without edits.
-/
namespace Rule30.ClockLimit
open ForwardLoom
open Weave (Block state width duration offset Hot Cold)
open ForwardLoom.Weave.Block
open Ruler (frame)

def cut (v : List Bool) (n : Nat) : Int := 147312*↑v.length+1293+1401*↑n
def waitingTime (u : List Bool) (i : Nat) := arrival (u.length+1) i-130

theorem boundary (u v : List Bool) (k : Nat) :
    let x := raw (u++v) k
    let n := copies (u.length+v.length) k
    let t := arrival u.length (u.count true)
    let p := cut v n
    (∀ r<t, frame x r p=(Weave.pair (17+r)).testBit 0) ∧
    Hot (frame x t) p true (program (text v)++train n) := by
  obtain ⟨h,b⟩ := raw_loaded (u++v) k
  rw [join_text,List.append_assoc,List.length_append] at h
  rw [List.length_append] at b
  have c := chart u
  have y := h.cross b
  have z : Weave.Loaded (raw (u++v) k) (inlet (u.length+v.length) k) (units u) :=
    ⟨(split h.1).1,h.2⟩
  have l := (z.first b).1
  have t : duration (units u) true=arrival u.length (u.count true) := by
    rw [duration,c.2.2.1,arrival,show Weave.wait true=725 by rfl];omega
  have j : inlet (u.length+v.length) k-↑(width (units u)) =
      cut v (copies (u.length+v.length) k) := by rw [c.1,inlet,cut];omega
  rw [t,j,c.2.2.2] at y
  rw [t,j,c.2.1] at l
  refine ⟨?_,y⟩
  intro r hr
  rw [l _ hr,Weave.pair,Weave.pair,show (17+3468*u.length+r)%34=(17+r)%34 by omega]

theorem control (u v : List Bool) (b : Bool) (k i : Nat)
    (low : i<u.count true+b.toNat) :
    let w := u++b::v
    let n := copies w.length k
    let p := cut v n
    let y := frame (raw w k) (waitingTime u i)
    y (p+178)=true ∧ Hot (frame (toggle y (p+178)) 130) p true
      (program (text v)++train n) := by
  let w := u++b::v
  let n := copies w.length k
  let p := cut v n
  let t := waitingTime u i
  let a := units u ++ short b
  obtain ⟨h,z⟩ := raw_loaded w k
  obtain ⟨sb,bw,bo,bt,_⟩ := short_step b
  obtain ⟨uw,uo,ut,us⟩ := chart u
  have e : (program (text w)++train n)=a++(turn::(program (text v)++train n)) := by
    unfold w a
    rw [join_text,concat,sb]
    simp only [List.append_assoc,List.cons_append,List.nil_append]
  change Weave.Loaded _ _ (program (text w)++train n) at h
  rw [e] at h
  have before : t≤duration a true := by
    rw [duration,show Weave.wait true=725 by decide]
    unfold a
    rw [Weave.time_add,us,ut,bt]
    unfold t waitingTime arrival
    omega
  have len : w.length=u.length+1+v.length := by
    unfold w;rw [List.length_append,List.length_cons];omega
  have pos : inlet w.length k-↑(width a)=p+1242 := by
    unfold a p cut n inlet
    rw [Weave.width_add,uw,bw,len];omega
  have phase : (17+offset a+t)%34=2%34 := by
    unfold a t waitingTime arrival
    rw [Weave.offset_add,uo,bo];omega
  have f := (section_ready h z before).adjust phase
  rw [pos,Cold,show Weave.span turn=1242 by rfl,show p+1242-↑(1242:Nat)=p by omega] at f
  exact trigger f.1 (f.2.adjust (by decide))

end Rule30.ClockLimit
