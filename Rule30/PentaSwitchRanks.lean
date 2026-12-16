import Rule30.PentaSwitchWall
import Rule30.PentaSwitchSource

/-! Reset on the first generated head. From strobe 72 onward the
physical rays have a new origin. The origin is a proof device for
the phase identities. No origin is given to the observer. -/
namespace Rule30.Penta.Switch
open Rotor.Front.Pair.Compass.Queue.Fast (Top)
open Rotor.Front.Pair.Compass.Queue.Flare.Tidepool (Film Free beforeEdit intervene restarted)
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Watched.Control.Motion.Vault (Ray.walk)
open Ruler (frame)
set_option Elab.async false

def ray : Nat → Nat
  | 0 => 9
  | 1 => 8
  | 2 => 6
  | 3 => 5
  | 4 => 3
  | _ => 0

def view (A : Film) : Needle.View := fun t i =>
  A (43+2*t) (227201+↑(ray i)+↑(43+2*t : Nat))

private def start : Bool → Bool → Bool → Nat
  | false,false,false => 4630
  | false,false,true => 4689
  | false,true,false => 4435
  | false,true,true => 4370
  | true,false,false => 4629
  | true,false,true => 4691
  | true,true,false => 4433
  | true,true,true => 4369

private def reference (p b f : Bool) : Row :=
  fun j => (start p b f).testBit (j-227201).toNat

def predicted (p b f : Bool) : Needle.View := fun t i =>
  frame (reference p b f) (2*t) (227201+↑(ray i))

private theorem origin (p b f : Bool) : Top (reference p b f) 227201 (start p b f) := by
  intro i
  rw [reference,show (227201+(i:Int)-227201).toNat=i by omega]

theorem original (p b : Bool) : view (run (row p b))=predicted p b false := by
  have r : Top (run (row p b) 43) 227244 (start p b false) := by
    have h := (loaded p b).run 43
    rw [show Ray.walk (data p b) 43=start p b false by cases p <;> cases b <;> decide +kernel] at h
    intro i
    rw [←h,frame];congr 1;omega
  funext t i
  have z := (r.run (2*t)) (ray i)
  rw [view,predicted,run_add,(origin p b false).run,←z,frame]
  congr 1
  omega

theorem shadow (p b f : Bool) :
    Top (branch p b f 187) 227388 (Ray.walk (start p b f) 144) := by
  have h : Top (run (row p b) 187) 227388 (Ray.walk (data p b) 187) := by
    intro i
    rw [←(loaded p b).run,frame];congr 1;omega
  have e : Ray.walk (start p b f) 144=toggle (Ray.walk (data p b) 187) 6 f := by
    cases p <;> cases b <;> cases f <;> decide +kernel
  rw [e]
  cases f
  · rw [ordinary];exact h
  intro i
  change veto (run (row p b) 187) 0 227394 (227388+↑i)=
    (Ray.walk (data p b) 187 ^^^ 2^6).testBit i
  rw [veto,run,Nat.testBit_xor,Nat.testBit_two_pow,h]
  split
  · rw [decide_eq_true (by omega),Bool.xor_true]
  rw [decide_eq_false (by omega),Bool.xor_false]

theorem before (p b f : Bool) (t i : Nat) (l : t<72) :
    view (branch p b f) t i=view (run (row p b)) t i := by
  rw [view,driven,beforeEdit (by omega : 43+2*t<187),view]

theorem after (p b f : Bool) (t i : Nat) (l : 72≤t) :
    view (branch p b f) t i=predicted p b f t i := by
  obtain ⟨k,rfl⟩ : ∃k,t=72+k := ⟨t-72,by omega⟩
  have h : Free (branch p b f) 187 := restarted (run (row p b)) 187 0 227394 f
  have a := ((shadow p b f).run (2*k)) (ray i)
  have c := (((origin p b f).run 144).run (2*k)) (ray i)
  rw [view,predicted,show 43+2*(72+k)=187+2*k by omega,h,
    show 2*(72+k)=144+2*k by omega,Ruler.add,c,←a,frame]
  congr 1
  omega

def key (p b f : Bool) : Needle.Key
  | 0 => !b
  | 1 => b
  | 2 => b ^^ f
  | 3 => false
  | 4 => false
  | _ => output p (b ^^ f)

private def segment (p b f : Bool) (i : Nat) := start p b f >>> ray i

private theorem checked (p b f : Bool) (i : Fin 6) :
    (segment p b f i.val).testBit 0=key p b f i.val ∧
    Ray.walk (segment p b f i.val) (2*2^i.val)=segment p b f i.val ^^^ 1 :=
  (show ∀p b f : Bool,∀i : Fin 6,(segment p b f i.val).testBit 0=key p b f i.val ∧
    Ray.walk (segment p b f i.val) (2*2^i.val)=segment p b f i.val ^^^ 1 by
      decide +kernel) p b f i

theorem masks (p b f : Bool) (i : Fin 6) : predicted p b f 0 i.val=key p b f i.val := by
  have e := (origin p b f).higher (ray i.val) 0
  rw [Int.natCast_zero,Int.add_zero] at e
  rw [predicted,Nat.mul_zero,Ruler.origin]
  exact e.trans (checked p b f i).1

theorem polarity (p b f : Bool) (i : Fin 6) (t : Nat) :
    predicted p b f (t+2^i.val) i.val=(!predicted p b f t i.val) := by
  have e := ((origin p b f).higher (ray i.val)).changed (checked p b f i).2
  rw [predicted,predicted,Nat.add_comm t,Nat.mul_add,Ruler.add]
  exact Bool.eq_not_of_ne (Ruler.front e (2*t)).1

theorem clock (p b f : Bool) : Needle.Counts (predicted p b f) 6 := by
  intro i l t h
  let j : Fin 6 := ⟨i,l⟩
  have flip : ∀t,predicted p b f (t+2^i) i=(!predicted p b f t i) := polarity p b f j
  have e : predicted p b f t i=predicted p b f 0 i := by
    obtain ⟨k,rfl⟩ := h
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ,show 2^(i+1)*k+2^(i+1)=2^(i+1)*k+2^i+2^i by
        rw [Nat.pow_succ];omega,flip,flip,Bool.not_not]
      exact ih
  rw [flip,e]
  exact ⟨rfl,rfl⟩

/-- Every available rank at and above the intervention agrees at
all its aligned strobes with an ordinary run of the other input
if the head is toggled, and with the original run if it is left alone. -/
theorem aligned (p b f : Bool) (i : Fin 6) (h : 2≤i.val) (t : Nat) (l : 72≤t)
    (d : 2^i.val ∣ t) :
    view (branch p b f) t i.val=view (run (row p (b ^^ f))) t i.val := by
  rw [after p b f _ _ l,original]
  clear l
  obtain ⟨k,rfl⟩ := d
  induction k with
  | zero =>
    rw [Nat.mul_zero,masks,masks]
    exact (show ∀p u v : Bool,∀j : Fin 6, 2≤j.val → key p u v j.val=key p (u ^^ v) false j.val
      by decide) p b f i h
  | succ k ih => rw [Nat.mul_succ,polarity,polarity,ih]

end Rule30.Penta.Switch
