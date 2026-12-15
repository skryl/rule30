import Rule30.CompassBellApertureTernary

/-!
At a fixed offset one edit has the same effect for all four digit
pairs. Four crossings later the high digit is the complement of
the low one. In particular it ignores the previous high digit.
-/
namespace Rule30.Watched.Control.Twelve.Stagger.Return

open Store
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reuse (Decision Routed)

def patch (x : Nat) := x ^^^ 2^17

/- Only the off-diagonal cases remain after ReturnCore.restored. -/
private def bank (u : Bool) (n : Nat) : List Nat :=
  match u,n with
  | _,0 => [patch (pattern true u (!u))]
  | false,1 => [0x591b3fc353f,0x191b3fc353f]
  | false,2 => [0x28550073757,0x7c550073757]
  | false,3 => [0x397797c353f,0x797797c353f]
  | true,1 => [0x56bbc873757]
  | true,2 => [0x19f857c353f]
  | true,3 => [0x3480073757]
  | _,_ => [pattern true u (!u)]

set_option maxHeartbeats 80000000 in
set_option maxRecDepth 15000 in
private theorem check : ∀ u : Bool, ∀ i : Fin 4, ∀ w∈bank u i.val,
    Banks.check 55 (fun z => (bank u (i.val+1)).contains (go 4 z%2^43))
      (plan (commands 6)) [block w]=true := by decide +kernel

variable {x k : Nat} {u v : Bool} {s : Row}

private theorem step {n : Nat} (l : n<4) (h : x%2^43∈bank u n) :
    move x%2^43∈bank u (n+1) := by
  have f : block x%2^55∈[block (x%2^43)] := by
    rw [List.mem_singleton]
    unfold block
    omega
  have j := initial (go 6 (block x)) (43+(plan (commands 4)).length)
  rw [time] at j
  have m : Match (go 4 (go 6 (block x))) (go 4 (go 6 (block x)%2^55)) 43 :=
    (Replay.transfer (commands 4) j).2
  rw [move,(combined 6 4 _).2,m.clip]
  simpa [go] using (certified _ (by decide) f (check u ⟨n,l⟩ _ h)).2

private theorem unchanged (h : Word x true u (!u)) :
    Word (after (patch x) 4) true u (!u) := by
  have p : ∀ i, i≤4 → after (patch x) i%2^43∈bank u i := by
    intro i
    induction i with
    | zero =>
      intro _
      have b : Match (patch x) (patch (pattern true u (!u))) 43 := by
        intro i hi
        rw [patch,patch,Nat.testBit_xor,Nat.testBit_xor,Match.same (n:=43) h i hi]
      change patch x%2^43∈bank u 0
      rw [b.clip]
      cases u <;> decide
    | succ i ih =>
      intro hi
      rw [Quarter.after_add]
      exact step (by omega) (ih (by omega))
  have b := p 4 (by decide)
  rw [show bank u 4=[pattern true u (!u)] by cases u <;> rfl,List.mem_singleton] at b
  exact b

theorem overwritten (h : Word x true u v) :
    Word (after (patch x) 4) true u (!u) := by
  by_cases b : u=v
  · subst v
    have p := (restored h 0 []).1
    rw [invert,pin,if_pos rfl] at p
    exact p
  have e : v=(!u) := by cases u <;> cases v <;> first | rfl | contradiction
  rw [e] at h
  exact unchanged h

def overwrite (s : Row) (k : Nat) := flip s (site k 17)

theorem Position.write (h : Position s (k+4) u v) :
    let w := overwrite s (k+4)
    Gap w 120 (run w 120) ∧ Position (run w 120) k u (!u) := by
  obtain ⟨x,p,rfl⟩ := h
  have a : (patch x).testBit 0=true := by
    rw [patch,Nat.testBit_xor,p.signals.1];decide
  obtain ⟨t,e⟩ := drain a 4 k
  have g := paired t e k probe
  rw [Nat.add_comm 4 k] at g
  dsimp only [overwrite]
  rw [edit,←show patch x=x ^^^ 2^17 from rfl,g.eq]
  exact ⟨g,_,overwritten p,rfl⟩

theorem Position.find (h : Position s (k+4) u v) :
    let w := overwrite s (k+4)
    s (site (k+4) 17)=(!u) ∧ w (site (k+4) 17)=u ∧
    w (site (k+4) 22)=u ∧ w (site (k+4) 35)=v := by
  dsimp only [overwrite,flip]
  rw [if_pos rfl,if_neg (by unfold site;omega),if_neg (by unfold site;omega),h.bits.1,
    Bool.not_not]
  exact ⟨rfl,rfl,h.bits.2.2⟩

theorem Position.written (h : Position s (k+4) u v) :
    Decision (overwrite s (k+4)) (30*(k+4)+88) (Quarter.second u (!u) k) := by
  obtain ⟨g,q⟩ := h.write
  obtain ⟨x,p,e⟩ := q
  obtain ⟨b,t⟩ := p.close k probe
  rw [←e] at t
  have r : Routed (overwrite s (k+4)) (120+(30*k+88)) (Quarter.second u (!u) k) :=
    ⟨_,b,g.trans t⟩
  rw [show 30*(k+4)+88=120+(30*k+88) by omega]
  exact r.decision

end Rule30.Watched.Control.Twelve.Stagger.Return
