import Rule30.BobbinLogicTailPrimeRotorTable

/-!
A physical strobe without a sampling clock. Two sites fourteen apart
stay equal until their first disagreement. This is the very tick
when all sixteen truth bits are present.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Rotor
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter Horizon

set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000
set_option exponentiation.threshold 22000

variable {x : Tape} {n i q t c j : Nat}

/-- Both sides of an A tile receive exactly the same pulse prefix. -/
private theorem parallel (h : Distance x n i) (d : drop x n=stock) (l : t≤12*i) :
    drop (steps x t) n=drop (steps x t) (n+14) := by
  have f : Distance x (n+14) i := farther d h 1
  have g := show trace _ _ _=_ from h
  have p := g.trans (show trace _ _ _=_ from f).symm
  obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le l
  rw [e,steps_add,Nat.add_comm t u,Profile.join,Profile.join,reverse_cancel] at p
  have z := (List.append_inj p ((size _ _ _).trans (size _ _ _).symm)).2
  rw [Repeat.before,Repeat.before,z,d,Rec.split,d,show drop stock 14=stock from shifted 1]

/-- A stationary pair stays equal while waiting for the marker front. -/
theorem Waiting.quiet (h : Waiting x n i) (j : Nat)
    (a : 80*j+144≤c+12*i) (l : t≤12*i+144*j) :
    steps x t (n+c+t)=steps x t (n+c+t+14) := by
  induction j with
  | zero =>
    have p := congrFun (parallel h.pulses h.field (t:=t) (by omega)) (c+t)
    rw [drop,drop,show n+(c+t)=n+c+t by omega,show n+14+(c+t)=n+c+t+14 by omega] at p
    exact p
  | succ j ih =>
    by_cases b : t≤12*i+144*j
    · exact ih (by omega) b
    have g := h.laps (j+1)
    obtain ⟨u,e⟩ := Nat.exists_eq_add_of_le (show 224*(j+1)≤c+t by omega)
    have p := congrFun (parallel g.pulses g.field (t:=t) (by omega)) u
    rw [drop,drop,show n+224*(j+1)+u=n+c+t by omega,
      show n+224*(j+1)+14+u=n+c+t+14 by omega] at p
    exact p

/-- Check every tick, advancing the ray with physical time. -/
private def observe (w a u k : Nat) : Nat → Bool
  | 0 => decide (k+14<w) && (a.testBit k != a.testBit (k+14))
  | d+1 => decide (k+14<w) && (a.testBit k == a.testBit (k+14)) &&
      observe w (masked w a (u%4)) (u >>> 2) (k+1) d

private theorem observed {w a u k m d : Nat} (l : 2≤w)
    (f : Window x n w a.testBit) (h : Horizon.Seen x n (d+m) u)
    (g : observe w a u k d=true) (e : t≤d) :
    (steps x t (n+k+t)≠steps x t (n+k+t+14) ↔ t=d) := by
  induction d generalizing x a u k t with
  | zero =>
    simp only [observe,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at g
    have z : t=0 := by omega
    subst t
    change x (n+k)≠x (n+k+14) ↔ 0=0
    rw [show n+k+14=n+(k+14) by omega,f k (by omega),f _ g.1]
    exact iff_of_true g.2 rfl
  | succ d ih =>
    simp only [observe,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at g
    cases t with
    | zero =>
      change x (n+k)≠x (n+k+14) ↔ 0=d+1
      rw [show n+k+14=n+(k+14) by omega,f k (by omega),f _ g.1.1,g.1.2]
      simp
    | succ t =>
      rw [Nat.succ_add,Horizon.Seen] at h
      have r := Horizon.forward f l
      rw [h.1] at r
      rw [show t+1=1+t by omega,steps_add,
        show n+k+(1+t)=n+(k+1)+t by omega,show steps x 1=push x from rfl,ih (t:=t) r h.2 g.2 (by omega)]
      omega

private theorem valid : ∀r : Fin 4,
    observe 1092 (bits 78) signal (154+20*r.val) (300+36*r.val)=true :=
  by decide +kernel

private theorem finish (h : Ready x n) (r : Fin 4) (l : t≤300+36*r.val) :
    (steps x t (n+(154+20*r.val)+t)≠steps x t (n+(154+20*r.val)+t+14) ↔
      t=300+36*r.val) := by
  have g := h.seen
  rw [show 1506=300+36*r.val+(1506-(300+36*r.val)) by omega] at g
  exact observed (by decide) (windows h).2 g (valid r) l

/-- Every tick, including the startup. Extra turns put the same event
farther west without changing the data. -/
theorem Waiting.event (h : Waiting x n (5*q)) (p : Nat) (l : t≤1308+168*q+144*p) :
    (steps x t (n+(714+80*p)+t)≠steps x t (n+(714+80*p)+t+14) ↔
      t=1308+168*q+144*p) := by
  let j := 7+3*q/4+p
  let r : Fin 4 := ⟨3*q%4,by omega⟩
  have e : 4*j+r.val=28+3*q+4*p := by unfold j r;simp only;omega
  by_cases a : t≤12*(5*q)+144*j
  · have u := h.quiet (c:=714+80*p) j (by omega) a
    exact iff_of_false (fun v => v u) (by omega)
  have g := h.laps j
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (show 12*(5*q+12*j)≤t by omega)
  have f := finish g.ready r (t:=v) (by omega)
  rw [←steps_add,hv.symm,show n+224*j+(154+20*r.val)+v=n+(714+80*p)+t by omega] at f
  rw [f]
  omega

theorem Waiting.table (h : Waiting x n (5*q)) (p : Nat) (f : Fin 16) :
    steps x (1308+168*q+144*p) (n+224*p+(168*q+Table.pin f))=
      f.val.testBit (q%4) := by
  have u := h.laps p
  rw [Nat.add_comm (5*q)] at u
  have d : Waiting (steps x (144*p)) (n+224*p) (5*q) := by
    have z := u.pulses.split
    rw [show 12*(12*p)=144*p by omega] at z
    have r := u.ready
    rw [Nat.mul_add,steps_add,show 12*(12*p)=144*p by omega] at r
    have v := z.1.stock u.field wind
    rw [show 12*(12*p)=144*p by omega] at v
    exact ⟨v,z.2,r⟩
  rw [Nat.add_comm (1308+168*q),steps_add]
  exact Table.output d f

/-- At the first disagreement the entire intervening word is fixed.
The least significant bit is the eastern end of the word. -/
def mark : Nat := 0b010100011111001

private theorem windowCode : ∀r : Fin 4,
    let a := roll 1092 (bits 78) signal (300+36*r.val)
    ∀j : Fin 15,a.testBit (454+56*r.val+j.val)=mark.testBit j.val := by
  decide +kernel

private theorem windowAt (h : Ready x n) (r : Fin 4) (j : Fin 15) :
    steps x (300+36*r.val) (n+(454+56*r.val+j.val))=mark.testBit j.val := by
  have g := h.seen
  rw [show 1506=(300+36*r.val)+(1506-(300+36*r.val)) by omega] at g
  have w := rolled (by decide : 2≤1092) (windows h).2 (Horizon.Seen.split g).1
  exact (w _ (show 454+56*r.val+j.val<1092 by omega)).trans (windowCode r j)

theorem Waiting.print (h : Waiting x n (5*q)) (p : Nat) (k : Fin 15) :
    steps x (1308+168*q+144*p) (n+2022+168*q+224*p+k.val)=mark.testBit k.val := by
  let j := 7+3*q/4+p
  let r : Fin 4 := ⟨3*q%4,by omega⟩
  have e : 4*j+r.val=28+3*q+4*p := by unfold j r;simp only;omega
  have g := windowAt (h.laps j).ready r k
  rw [←steps_add,show 12*(5*q+12*j)+(300+36*r.val)=1308+168*q+144*p by omega,
    show n+224*j+(454+56*r.val+k.val)=n+2022+168*q+224*p+k.val by omega] at g
  exact g

end Field.Pair.Prime.Rotor
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
