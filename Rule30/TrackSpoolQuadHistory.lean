import Rule30.TrackSpoolQuadRun

/-! A second, causal schedule on the same board. It samples
literal words at the return, the first carry at T−5 and the
second at T−6. Consecutive observed generations are now one
or more inverse layers apart. -/
namespace Rule30.TrackSpool.Quad.History
open HiddenTile.Ivy.Fifo (Word)
open Cross (cross)
set_option Elab.async false
set_option maxHeartbeats 1400000
set_option maxRecDepth 5000

def edge (z : Int) (i : Nat) (b : Bool) := unitAt z i-(if b then 0 else 38)
def literal (x : Row) (s : Nat) (z : Int) (b : Bool) (i : Nat) (v : Bool) :=
  x (edge z i b-(if v then 21 else 0)+↑(s+6:Nat))
def index (a b : Bool) (i : Nat) := 3*i+(if b then a.toNat else 2)
def sourceAt (z : Int) (a b : Bool) (i : Nat) :=
  pairAt (unitAt z (index a b i)) a.toNat
def route (x : Row) (s : Nat) (z : Int) (a b : Bool) (i : Nat) (v : Bool) :=
  x (sourceAt z a b i-(if v then if b then 33 else 24 else 7)+↑(s+1:Nat))
def flag (x : Row) (s : Nat) (z : Int) (r n : Nat) :=
  x (along z r n-6+↑(s+1:Nat))
def constant (x : Row) (s : Nat) (z : Int) (p : Bool) :=
  x (z+↑(s+6:Nat)+(if p then 3 else 1))

variable {x : Row} {z : Int} {P w : Word} {r m i s e : Nat} {q : Q} {p b : Bool}

theorem pin (q : Q) (b : Bool) :
    let v := (cross ((code q).take 5) (token b)).2
    v[6]?=some q.lo ∧ v[7]?=some false ∧ v[24]?=some (!q.lo && !b) ∧
    v[33]?=some (!q.lo && b) := by
  rcases q with ⟨j,k⟩
  cases j <;> cases k <;> cases b <;> decide +kernel

theorem stage (d : Live x s z q w) (l : i<w.length) :
    (cross ((code q).take 5) w).2[i]?=some (Cross.raw x (s+1) (z-↑i)) := by
  have f : Cross.border x (s+1) z 5=(code q).take 5 := by rw [←d.1];rfl
  have h := Cross.block x (s+1) z 5 w.length
  rw [f,show s+1+5=s+6 by omega,d.2] at h
  rw [h];exact Cross.look _ _ _ _ _ l

theorem two (d : Live x s z q (token b)) (v : Bool) :
    Cross.raw x (s+6) (z-(if v then 21 else 0))=(v && b) := by
  have h (i : Nat) (l : i<38) := Cross.look x (s+6) z (token b).length i
    (by rw [tokenWidth];exact l)
  cases v
  · have f := h 0 (by decide)
    rw [d.2,Int.natCast_zero] at f
    exact Option.some.inj f.symm
  have f := h 21 (by decide)
  rw [d.2] at f
  exact Option.some.inj f.symm

theorem initialPins (d : Live x s z q (layer P p r m b)) (l : i<r) (c v : Bool) :
    literal (run x (s+6)) s z c i v=(v && decide (b=c)) := by
  have h := blocks (n:=4) (b:=b) (level d l) (i:=0) (by decide)
  rw [pairAt,Nat.mul_zero,Int.natCast_zero,Int.sub_zero,turn] at h
  have a := two (head (v:=token (!b)) h) v
  have f := two (jump (v:=token (!b)) h (switch q b).1) v
  rw [tokenWidth] at f
  rw [literal,edge]
  cases c
  · cases b <;> exact f
  rw [if_pos rfl,Int.sub_zero]
  cases b <;> exact a

theorem selected (d : Live x s z q (layer P p r m b)) (a c : Bool)
    (l : index a c i<r) (u : c=false → a=false) (v : Bool) :
    route (run x (s+1)) s z a c i v=(v && decide (q.lo=a ∧ b=c)) := by
  have h := blocks (n:=4) (b:=b) (level d l) (i:=a.toNat) (by cases a <;> decide)
  have f := head (v:=token (!b)) (u:=token b) h
  have e (j : Nat) (k : j<38) := stage f (i:=j) (by rw [tokenWidth];exact k)
  obtain ⟨_,m,n,t⟩ := pin (turn q a.toNat) b
  cases v
  · exact Option.some.inj ((e 7 (by decide)).symm.trans m)
  cases c
  · obtain rfl := u rfl
    have k := Option.some.inj ((e 24 (by decide)).symm.trans n)
    rcases q with ⟨g,h⟩
    cases b <;> cases g <;> exact k
  have k := Option.some.inj ((e 33 (by decide)).symm.trans t)
  rcases q with ⟨g,h⟩
  cases a <;> cases b <;> cases g <;> exact k

theorem finish (d : Live x s z q (ribbon P p r m w)) :
    flag (run x (s+1)) s z r w.length=(sweep P p q (w.take m)).lo := by
  have f := head (u:=token true) (v:=bits "111") (endAt d)
  exact Option.some.inj ((stage f (i:=6) (by rw [tokenWidth];decide)).symm.trans (pin _ _).1)

theorem stable (g : Front.East x z) (e : Nat) (p : Bool) :
    constant (run x (date e+6)) (date e) z p=p := by
  have h := Cross.later e
  rw [constant,Window.downstream g _ _ (by split <;> omega),Pulse.travel,Pulse.base,date]
  cases p
  · rw [decide_eq_false (by simp;omega)]
  rw [decide_eq_true (by simp;omega)]

end Rule30.TrackSpool.Quad.History
