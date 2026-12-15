import Rule30.Fanout
import Rule30.WatchHeadEmitterForever

/-!
Transport an arbitrary active bit string along the moving left
edge of a carry board. A zero on the final flag makes the code
self-delimiting. A known phase gives an injective transformation
of each prefix separately, including through arbitrary later use.
-/
namespace Rule30.HeadBeacon
open Rotor.Front.Pair.Compass.Pulse (Word)
open Fanout (observe width)
open Counter (tap)

def block : Word → Word
  | [] => [false]
  | b::w => true::b::block w

def store (c : Bool) (w : Word) := (!c)::block w

theorem blockLength (w : Word) : (block w).length=2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp only [block,List.length_cons,ih];omega

theorem size (c : Bool) (w : Word) : (store c w).length=2*w.length+2 := by
  rw [store,List.length_cons,blockLength]

theorem free {u v z y : Word} (h : block u++z=block v++y) : u=v := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [block]
  | cons b u ih =>
    cases v with
    | nil => simp [block] at h
    | cons a v =>
      simp only [block,List.cons_append,List.cons.injEq,true_and] at h
      rw [h.1,ih h.2]

theorem prefixCode {c b : Bool} {u v z y : Word} (h : store c u++z=store b v++y) :
    c=b ∧ u=v := by
  simp only [store,List.cons_append,List.cons.injEq] at h
  exact ⟨Bool.not_inj h.1,free h.2⟩

theorem narrow (z : Word) (t n : Nat) :
    (observe z t).take n=observe (z.take n) t := by
  have e := Fanout.append (z.take n) (z.drop n)
  rw [List.take_append_drop] at e
  have a := e.after t
  apply List.ext_getElem
  · simp
  intro i h g
  have k : i<(z.take n).length := by simpa using g
  have b := Fanout.tap_lt k
  rw [List.getElem_take]
  simp only [Fanout.observe,List.getElem_ofFn]
  exact a _ (by omega)

theorem inverse {z v : Word} (t : Nat) (e : observe z t=observe v t) : z=v := by
  have h := congrArg (Fanout.decodeLeft t) e
  rwa [Fanout.recoverLeft,Fanout.recoverLeft] at h

theorem exactPrefix {c b : Bool} {u v : Word} (t : Nat)
    (e : ∀ i, (a : i<(store c u).length) → (d : i<(store b v).length) →
      (observe (store c u) t)[i]'(by simpa using a)=
        (observe (store b v) t)[i]'(by simpa using d)) : c=b ∧ u=v := by
  let n := min (store c u).length (store b v).length
  have a : n≤(store c u).length := Nat.min_le_left _ _
  have b' : n≤(store b v).length := Nat.min_le_right _ _
  have h : (observe (store c u) t).take n=(observe (store b v) t).take n := by
    apply List.ext_getElem
    · simp;omega
    intro i l r
    rw [List.getElem_take,List.getElem_take]
    exact e i (by simp at l;omega) (by simp at r;omega)
  rw [narrow,narrow] at h
  have p := inverse _ h
  by_cases z : (store c u).length≤(store b v).length
  · rw [show n=(store c u).length by unfold n;omega,List.take_length] at p
    have g := List.take_append_drop (store c u).length (store b v)
    rw [←p] at g
    exact prefixCode (c:=c) (b:=b) (u:=u) (v:=v) (z:=(store b v).drop (store c u).length) (y:=[]) (by rw [List.append_nil,g])
  rw [show n=(store b v).length by unfold n;omega,List.take_length] at p
  have g := List.take_append_drop (store b v).length (store c u)
  rw [p] at g
  exact prefixCode (c:=c) (b:=b) (u:=u) (v:=v) (z:=[]) (y:=(store c u).drop (store b v).length) (by rw [List.append_nil,g])

def before (z : Word) := observe z (2^z.length-1)

theorem sameLength (z : Word) : (before z).length=z.length := Fanout.length ..

theorem prepare (z : Word) (s : Nat) : observe (before z) (s+1)=observe z s := by
  have l : 0<2^z.length := Nat.two_pow_pos _
  rw [before,Fanout.compose,show 2^z.length-1+(s+1)=2^z.length+s by omega,
    ←Fanout.compose,Fanout.return_word _ _ (Nat.dvd_refl _)]

theorem instant (z : Word) : observe z 0=z :=
  Fanout.return_word _ _ (Nat.dvd_zero _)

theorem raw (z : Word) (s : Nat) (i : Nat) (h : i<z.length) :
    Carrier.ray (Fanout.seed (before z)) (s+1) (tap i)=
      (observe z s)[i]'(by simpa using h) := by
  have e := prepare z s
  have a : i<(observe (before z) (s+1)).length := by rw [e,Fanout.length];exact h
  have g := congrArg (fun w : Word => w[i]?) e
  dsimp only at g
  rw [List.getElem?_eq_getElem a,List.getElem?_eq_getElem (by simpa using h)] at g
  simp only [Fanout.observe,List.getElem_ofFn] at g ⊢
  exact Option.some.inj g

end Rule30.HeadBeacon
