import Rule30.QueueDialVoteEncoding

/-!
The final vote is a raw Queue cell at its true launch. At the
inspection three different single-site edits on separate copies
give the whole matching future and full stationary trace. The
receiver samples only the column at zero.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
open Tower.Sentry.Canal
open Compass.Pulse (Word)
open Flare.Focus.Path (live)
open Watched.Control.Seven.Edge.Sound

def trace (m : Nat) (v : Bits) (y : Row) (i : Nat) :=
  if i<date m then column (initial m v) i else column y (i-date m)

variable (m : Nat) (v : Bits) (l : 127≤m)
include l

theorem advance (i : Nat) (a : live machine (tape m v) (i+1)) :
    let c := clock m v l
    let u := Binary.elapsed machine (tape m v) i
    let s := state m v i
    Binary.State c s u ∧ Binary.parse c 4 (c.row u) i s.tape=true ∧
    ∃ k,0<k ∧ (∀z,Binary.Move c [1,2,1] (c.row u) z ↔ z=k) ∧
      u+k=Binary.elapsed machine (tape m v) (i+1) ∧
      Binary.State c (CTS.next s) (u+k) :=
  Binary.move (loaded m v l) rfl a

theorem contact :
    let c := clock m v l
    let u := Binary.elapsed machine (tape m v) (K m)
    let s := state m v (K m)
    s.tape.head?=some v.c ∧ Binary.State c s u ∧
    Binary.parse c 4 (c.row u) (K m) s.tape=true ∧
    c.P*u=date m ∧ c.tap (K m+1)+↑(c.P*u)=d m+41 ∧
    c.row u (c.tap (K m+1))=v.c := by
  have h := advance m v l _ (here m v)
  obtain ⟨a,b⟩ := raw m v l
  rw [←whenRead m v] at b
  have q := tapped m v l
  rw [j] at q
  dsimp only at h ⊢
  refine ⟨head m v,h.1,h.2.1,b,by rw [b,q],?_⟩
  rw [Fast.Clock.row,Ruler.frame,b,a,q,arrive m v l]
  have u := bits m v l
  simp only [Prod.mk.injEq] at u
  exact u.2.2

theorem full (w : Bits) (i : Nat) :
    trace m v (stage m w) i=column (initial m w) i := by
  by_cases h : i<date m
  · have q (z : Bits) : Watched.Control.Seven.Edge.Sound.Quiet (initial m z) i :=
      fun t g => earlier m z l t (by omega)
    rw [trace,if_pos h,column,column,((q v).lower (west m v l)).current,
        ((q w).lower (west m w l)).current]
  rw [trace,if_neg h,←arrive m w l,column,column,←run_add,
    show date m+(i-date m)=i by omega]

theorem changed (w : Bool) (i : Nat) :
    let x:=run (initial m v) (date m)
    trace m v (Tower.trial x (d m+24) (!w)) i=column (initial m {v with a:=w}) i ∧
    trace m v (Tower.trial x (d m+30) (!w)) i=column (initial m {v with b:=w}) i ∧
    trace m v (Tower.trial x (d m+41) w) i=column (initial m {v with c:=w}) i := by
  dsimp only
  rw [arrive m v l,setLeft m v l,setMiddle m v l,setTop m v l,
    full m v l,full m v l,full m v l]
  exact ⟨rfl,rfl,rfl⟩

theorem effect (w : Bool) :
    let x:=run (initial m v) (date m)
    (∃i,triple (trace m v (Tower.trial x (d m+41) w)) i) ↔
    Repetition.vote v.a v.b w=true := by
  dsimp only
  rw [arrive m v l,setTop m v l,funext (full m v l {v with c:=w})]
  let y := initial m {v with c:=w}
  change _ ↔ Bits.result {v with c:=w}=true
  rw [←reports m _ l]
  constructor
  · rintro ⟨i,s,rfl,a,b,c⟩
    exact ⟨s+2,by omega,by rw [show s+2-2=s by omega];exact a,
      by rw [show s+2-1=s+1 by omega];exact b,c⟩
  rintro ⟨i,h,a,b,c⟩
  exact ⟨i,i-2,by omega,a,by rw [show i-2+1=i-1 by omega];exact b,
    by rw [show i-2+2=i by omega];exact c⟩

omit l in
private theorem removeHead (c : Fast.Clock) (n k t : Nat) (b : Int) (u : Word)
    (e : c.E+n=Binary.age k (true::u)) (h : c.P*n=t)
    (g : c.tap (k+1)+↑t=b) (w : c.row n (c.tap (k+1))=true) :
    ¬Binary.Mark c [1,2,1] 2
      (fun i => Tower.trial (run c.x t) b false (i+↑t)) := by
  apply Binary.noMark e
  constructor
  · change Tower.trial _ _ _ (c.tap (k+1)+↑t)≠c.row n (c.tap (k+1))
    rw [g,Tower.trial,if_pos rfl,w]
    decide
  intro i hi
  change Tower.trial _ _ _ (i+↑t)=c.row n i
  rw [Tower.trial,if_neg (by omega),Fast.Clock.row,Ruler.frame,h]

theorem copied (p : v.c=true) :
    ∃u,output v=true::u ∧
    let c := clock m v l
    let z := Tower.trial (run c.x (date m)) (d m+41) false
    ¬Binary.Mark c [1,2,1] 2 (fun i => z (i+↑(date m))) := by
  have a := ages m v
  have y : (output v).head?=some true := by
    have q := head m v
    rw [generated,p] at q
    exact q
  cases f : output v with
  | nil => rw [f] at y;contradiction
  | cons b u =>
    rw [f] at y a
    have e : b=true := Option.some.inj y
    rw [e] at a
    refine ⟨u,by rw [e],?_⟩
    dsimp only
    obtain ⟨_,_,_,h,g,w⟩ := contact m v l
    rw [whenRead] at h g w
    rw [h] at g
    exact removeHead (clock m v l) (duration m v) (K m) (date m) (d m+41) u a h g (w.trans p)

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Vote
