import Rule30.TwoBarringtonWire

/-!
Install an arbitrary list of constant or literal pins behind one
independent request bit on the five-state clock. The inverse tape
can mix the other values in the initial row. Each is present alone
at its physical command launch.
-/
namespace Rule30.Two.Reach.Unique.Board
open Barrington (Script Pin)
open Feedback Feedback.Five

variable {α : Type}

def count (u : Script α) := u.length+1
def span (u : Script α) := turns (count u)+delay (count u)
def deadline (u : Script α) := date (count u)
def query (u : Script α) : Int := 6*↑(span u)-1
def site (u : Script α) (k : Nat) := query u-18*k
def word (u : Script α) (v : α → Bool) (b : Bool) := b::u.map (Barrington.read v)
def install (u : Script α) (v : α → Bool) (b : Bool) := board (word u v b) 2

theorem word_size (u : Script α) (v : α → Bool) (b : Bool) :
    (word u v b).length=count u := by simp [count,word]

theorem pulse (u : Script α) (v : α → Bool) (b : Bool) (t : Nat) :
    detector.fires (run (install u v b) t) ↔
      t=deadline u ∧ eval (word u v b) 2=0 := by
  rw [install,Five.pulse,word_size];rfl

theorem request (u : Script α) (v : α → Bool) (i : Int) :
    install u v true i≠install u v false i ↔ i=query u := by
  rw [install,install,word,word,Five.single,List.length_map];rfl

theorem launch (u : Script α) (v : α → Bool) (b : Bool) (x y : List Bool) (c : Bool)
    (e : word u v b=x++c::y) :
    run (install u v b) (39*x.length) (site u x.length)=c := by
  let d := delay (count u)
  have a := start (word u v b) d 2
  rw [e] at a
  have h := a.execute.command
  have l : (x++c::y).length=count u := by rw [← e,word_size]
  change run (Five.seed (x++c::y) d 2) (13*(3*x.length)) (-1-6*↑(3*x.length:Nat))=c at h
  unfold install board placed Wall.place
  rw [e,l,Recurrent.translate]
  rw [show 39*x.length=13*(3*x.length) by omega,
      show site u x.length-6*↑(turns (count u)+delay (count u))= -1-6*↑(3*x.length:Nat)
        by unfold site query span;omega]
  exact h

theorem physical (u : Script α) (v : α → Bool) (b : Bool) (x y : Script α)
    (p : Pin α) (e : u=x++p::y) :
    let i := x.length+1
    run (install u v b) (39*i) (site u i)=Barrington.read v p := by
  have h : word u v b=(b::x.map (Barrington.read v))++Barrington.read v p::y.map (Barrington.read v) := by
    rw [word,e,List.map_append,List.map_cons,List.cons_append]
  simpa only [List.length_cons,List.length_map] using launch u v b _ _ _ h

theorem leading (u : Script α) (v : α → Bool) (b : Bool) : install u v b (query u)=b := by
  simpa [site,Rule30.run] using launch u v b [] (u.map (Barrington.read v)) b rfl

def encoding (u : Script α) (v : List Bool → α → Bool) (b : Bool) :=
  patch Parity.period (fun _ => -66*↑(span u)) (fun _ => 72*span u+8)
    (fun w => install u (v w) b)

theorem geometry (u : Script α) (v : List Bool → α → Bool) (b : Bool) (w : List Bool) :
    (encoding u v b).start w= -66*↑(span u) ∧
      ((encoding u v b).data w).length=72*span u+8 := by
  simp only [encoding,patch,List.length_ofFn,and_self]

theorem encoded (u : Script α) (v : List Bool → α → Bool) (b : Bool) (w : List Bool) :
    (encoding u v b).row w=install u (v w) b := by
  apply patched
  · intro i hi
    let n := span u
    let j := (-66*(n:Int)-i-1).toNat
    have e : Parity.period.read j=decide (j%2=0) := by
      exact (show ∀ r : Fin Parity.period.bits.length,
        Parity.period.bits.get r=decide (r.val=0) by decide) ⟨_,Nat.mod_lt j Parity.period.positive⟩
    let cs := word u (v w) b
    have fix := exterior cs (delay (count u))
    rw [show cs.length=count u from word_size _ _ _] at fix
    change i< -66*n at hi
    change Parity.period.read j=board cs 2 i
    rw [board,placed,Wall.place,show cs.length=count u from word_size _ _ _,e,Five.seed,
      if_pos (by unfold n span at *;omega),fix _ (by unfold n span at *;omega),Wall.stripe]
    unfold j n span at *
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];omega)
  · intro i hi
    change -66*↑(span u)+↑(72*span u+8:Nat)≤i at hi
    unfold span at hi
    rw [install,board,placed,Wall.place,word_size,Five.seed,if_neg (by omega),if_neg (by omega)]

end Rule30.Two.Reach.Unique.Board
