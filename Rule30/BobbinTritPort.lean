import Rule30.BobbinTritProbe
import Rule30.BobbinWeftPort

/-! The growing trits on the rejecting orbit of the same stationary
alarm. Every trit starts from literal inputs. A leading trit permits
an empty input list. -/
namespace Rule30.ForwardLoom.Bobbin.Trit
open HiddenTile.Ivy.Fifo (Word line table)
open Fifo (phase)
open Weft (Port)
open Rotor.Front.Pair.Compass
set_option Elab.async false
set_option maxRecDepth 12000

def store (s : List (Word → Word → Digit)) (x y : Word) : Tape := 0::s.map (fun f => f x y)
def port (f : Word → Bool) (s : List (Word → Word → Digit)) : Port where
  accept := f
  code x y := raw (pack (store s x y))
  size := 15*(3*(s.length+1))+4
  width x y := by
    rw [rawSize]
    have a (v : Tape) : (pack v).length=3*v.length := by
      induction v with
      | nil => rfl
      | cons d v ih =>
        rw [pack,List.flatMap_cons,List.length_append,←pack,ih,List.length_cons,
          show (triple d).length=3 from rfl,Nat.mul_succ,Nat.add_comm]
    rw [a,store,List.length_cons,List.length_map]
  safe x y _ := ongoing (loaded _) (List.cons_ne_nil _ _)

variable (c : Port) (x y : Word)

def start := c.offset x y+c.size
def sweep (v : Tape) := time (start c x y) v
def action (v : Tape) (i n : Nat) := rank (sweep c x y v n) i n

def Seen (j : Nat) (k : Digit) (b : Bool) :=
  phase j=rule k ∧ table source j=glyph (k+1) ∧ Weft.Head c.task x y j b ∧
  ∃u,Weft.seen c.task x y j (b::u) ∧
    Weft.seen c.task x y (j+1) (u++(if b then glyph (k+1) else []))

variable {v l r : Tape} {d : Digit}

theorem initial (e : c.accept x=false) (g : c.code x y=raw v) :
    Placed (Weft.seed c.task x y) (start c x y) v := by
  have h := c.tracks x y e c.size (Nat.le_of_eq (c.width _ _))
  have y0 : c.size=(raw v).length := by rw [←g,c.width]
  rw [g,y0] at h
  unfold start
  rw [y0]
  exact ⟨h.1.trans (loaded v).1,h.2.trans (loaded v).2⟩

theorem grows (e : c.accept x=false) (g : c.code x y=raw v) (a : v≠[]) (n : Nat) :
    let t := sweep c x y v n
    n<Weft.time c.task x y t ∧ n<(layer v n).length ∧
    Weft.seen c.task x y t (layer v n) ∧
    ∀u, ¬Watched.alarm.fires (run (Weft.row c.task x y) u) := by
  have f := turn (initial _ _ _ e g) n
  have h : n<sweep c x y v n := by
    have m := late (start c x y) a n
    have b : 0<start c x y := by unfold start Port.offset;omega
    unfold sweep
    omega
  exact ⟨Nat.lt_of_lt_of_le h (Weft.elapsed c.task x y e _),wide v a _,
    Weft.read _ _ _ (Weft.forever c.task x y e _) f.2,Weft.quiet c.task x y e⟩

theorem observes (e : c.accept x=false) {j : Nat} {k : Digit} {b : Bool}
    (h : Write (Weft.seed c.task x y) j k b) : Seen c x y j k b := by
  obtain ⟨p,q,u,a,f⟩ := h
  have v := Weft.forever c.task x y e
  exact ⟨p,q,⟨u,a⟩,u,Weft.read _ _ _ (v _) a,Weft.read _ _ _ (v _) f⟩

theorem pulses (e : c.accept x=false) (g : c.code x y=raw (pack (l++d::r))) (n : Nat) (k : Digit) :
    Seen c x y (action c x y (pack (l++d::r)) l.length n k) k (bit d n k) :=
  observes _ _ _ e (steps (initial _ _ _ e g) _ _)

theorem rotating (e : c.accept x=false) (g : c.code x y=raw (pack (l++d::r))) (n : Nat) :
    let v := pack (l++d::r)
    let t := sweep c x y v n
    let j := action c x y v l.length n
    let q := action c x y v l.length (n+1)
    let a := bit d n 1
    let b := bit d n 2
    n<Weft.time c.task x y t ∧ n<(layer v n).length ∧
    Weft.seen c.task x y t (layer v n) ∧
    Seen c x y (j 1) 1 a ∧ Seen c x y (j 2) 2 b ∧
    Seen c x y (q 1) 1 (!(a || b)) ∧ Seen c x y (q 2) 2 a ∧
    Seen c x y (q 0) 0 b := by
  have z : pack (l++d::r)≠[] := by
    rw [pack,List.flatMap_append,List.flatMap_cons]
    simp [triple]
  obtain ⟨u,w,h,_⟩ := grows c x y e g z n
  have p := pulses c x y e g (n+1) 1
  have m := pulses c x y e g (n+1) 2
  have f := pulses c x y e g (n+1) 0
  rw [(ternary d n).1] at p
  rw [(ternary d n).2] at m
  rw [show bit d (n+1) 0=bit d n 2 from rotation d n 2] at f
  exact ⟨u,w,h,pulses _ _ _ e g _ _,pulses _ _ _ e g _ _,p,m,f⟩

end Rule30.ForwardLoom.Bobbin.Trit
