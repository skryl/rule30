import Rule30.HiddenFollowPhaseScriptInput

/-!
Ordinary Rule 30 carries out an arbitrary finite program of
hold and write instructions. A single bit is sampled at the
same times and positions on every program. After the program
ends the last value is retained indefinitely.
-/
namespace Rule30.HiddenFollow.Phase.Script
open Ruler (frame)
open Loop.Refire (East)

def eval (d : Bool) : List Op → Bool
  | [] => d
  | a::u => eval (a.apply d) u

def time (n : Nat) := 1909+92352*n
def site (n : Nat) : Int := -503-31824*↑n

variable {x : Row} {a b c d : Bool} {j : Int} {u v : List Op}

theorem boot (h : East x (-1737) (Bridge.word a b c))
    (r : Deck x (-1737) 3 (one::tape u)) :
    Live (frame x 1909) (-2931) (!((a || b) && c)) (tape u) := by
  obtain ⟨g,z,f⟩ := Bridge.launch h
  have y := ((r.wait g).rephase f).read z
  have w : ∀ e : Bool, 1409+12*e.toNat+(Tap.start (Bridge.enter e)+1)=1909 := by decide
  have k : ∀ e, Tap.value (Bridge.enter e)=(!e) := by decide
  rw [←Ruler.add,w,k] at y
  exact y

theorem Live.run (h : Live x j d (tape (u++v))) :
    Live (frame x (92352*u.length)) (j-124176*↑u.length) (eval d u) (tape v) := by
  induction u generalizing x j d with
  | nil => simpa [Ruler.origin,eval] using h
  | cons a u ih =>
    rw [List.cons_append,tape] at h
    have z := ih h.slot
    rw [←Ruler.add] at z
    rw [eval,List.length_cons,show 92352*(u.length+1)=92352+92352*u.length by omega,
      show j-124176*↑(u.length+1)=j-124176-124176*↑u.length by omega]
    exact z

theorem orbit (a b c : Bool) (u v : List Op) :
    let x := load a b c (u++v)
    let j := (-2931:Int)-124176*↑u.length
    run x 155 0=(a || b) ∧ run x 375 0=(run x 155 0 && c) ∧
    Live (frame x (time u.length)) j (eval (!run x 375 0) u) (tape v) ∧
    run x (time u.length) (site u.length)=eval (!run x 375 0) u := by
  obtain ⟨h,r⟩ := loaded a b c (u++v)
  obtain ⟨g,k⟩ := Loop.Refire.Station.station (Bridge.upper h)
  have z := (boot h r).run
  rw [←Ruler.add] at z
  refine ⟨g,k,?_⟩
  rw [k,g]
  refine ⟨z,?_⟩
  have y := z.1.raw
  rw [frame,show (-2931:Int)-124176*↑u.length+519+↑(1909+92352*u.length:Nat)=site u.length by
    unfold site
    omega] at y
  exact y

theorem retain (a b c : Bool) (u : List Op) (m : Nat) :
    let x := load a b c u
    run x (time u.length+1776*m) (site u.length-612*↑m)=eval (!run x 375 0) u := by
  have z := (orbit a b c u []).2.2.1
  rw [List.append_nil] at z
  have h : Tap.Ready (frame (load a b c u) (time u.length))
      (-2931-124176*↑u.length) (eval (!run (load a b c u) 375 0) u) := z
  have g := (h.repeat m).raw
  rw [←Ruler.add,frame,show (-2931:Int)-124176*↑u.length-2388*↑m+519+
      ↑(time u.length+1776*m:Nat)=site u.length-612*↑m by unfold time site;omega] at g
  exact g

end Rule30.HiddenFollow.Phase.Script
