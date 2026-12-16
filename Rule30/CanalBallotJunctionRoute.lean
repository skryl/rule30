import Rule30.CanalBallotJunctionSeed

/-! The returned bit determines pulse versus permanent lock. Every
positive branch also supplies a full repair inlet two rounds later. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
open Meter.Thirteen (FirstAt)
open Screen (Seen)
set_option Elab.async false

variable {x : Row} {b s : Int} {p q e u v : Bool} {i k t z w n : Nat}

theorem genuine (x : Row) (s : Int) : path x s false false false=run x := by
  funext i
  simp only [path,Repair.genuine,prior,branch,Gate.ordinary,←run_add]
  split
  · rfl
  split
  · rw [show 14+(i-14)=i by omega]
  rw [show 14+19+(i-33)=i by omega]

theorem after33 (x : Row) (s : Int) (e u v : Bool) (i : Nat) :
    path x s e u v (33+i)=Repair.path (prior x s e) s u v i := by
  rw [path,if_neg (by omega),if_neg (by omega),Nat.add_sub_cancel_left]

theorem after53 (x : Row) (s : Int) (e u v : Bool) (i : Nat) :
    path x s e u v (53+i)=run (remaining x s e u v) i := by
  rw [show 53=33+20 by decide,Nat.add_assoc,after33,Repair.after]
  rfl

theorem later (x : Row) (s : Int) (e u v : Bool) (a : 53≤t) (i : Nat) :
    path x s e u v (t+i)=run (path x s e u v t) i := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le a
  rw [Nat.add_assoc,after53,after53,run_add]

theorem Seed.early (h : Seed x b p q) (e u v : Bool) (k : Nat) (a : i<53) :
    ¬hit (path x (b-41) e u v i) (b-41-41*↑k) := by
  by_cases r : i<14
  · rw [path,if_pos r]
    exact h.one.1.dark k _ r
  by_cases g : i<33
  · rw [path,if_neg r,if_pos g]
    exact (h.two e).1.dark k _ (by omega)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  rw [after33,Repair.path,if_pos (by omega)]
  exact (h.three e u).1.dark k _ (by omega)

theorem Seed.deliver (h : Seed x b p q) (a : allowed e u v=true)
    (r : result p q e u v=true) (k : Nat) :
    let y := path x (b-41) e u v
    FirstAt (fun t => hit (y t) (b-41-41*↑k)) (129+129*k) ∧
    Pulse (y (129+129*k)) (b-41-41*↑k) := by
  have g := checked p q e u v
  rw [check,a,if_neg (by decide),if_pos r,Bool.and_eq_true] at g
  obtain ⟨t,z⟩ := (h.tail e u v).emit g.1 (by decide)
  obtain ⟨⟨j,w⟩,y⟩ := Canal.deliver t z k
  dsimp only [FirstAt]
  rw [show 129+129*k=53+(76+129*k) by omega,after53]
  refine ⟨⟨j,?_⟩,y⟩
  intro i f
  by_cases c : i<53
  · exact h.early _ _ _ _ c
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
  rw [after53]
  exact w _ (by omega)

theorem Seed.lock (h : Seed x b p q) (a : allowed e u v=true)
    (r : result p q e u v=false) :
    trace (remaining x (b-41) e u v) (b-41) 65 301 ∧
    Locked (run (remaining x (b-41) e u v) 301) (b-41) 366 := by
  have g := checked p q e u v
  rw [check,a,if_neg (by decide),r,if_neg (by decide)] at g
  exact (h.tail e u v).lock g (by decide)

theorem Seed.deny (h : Seed x b p q) (a : allowed e u v=true)
    (r : result p q e u v=false) (k i : Nat) :
    ¬hit (path x (b-41) e u v i) (b-41-41*↑k) := by
  by_cases c : i<53
  · exact h.early _ _ _ _ c
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
  rw [after53]
  obtain ⟨t,z⟩ := h.lock a r
  exact (t.off z.forever) k j

theorem inspectWord (h : Gate.Match x s n t z) (m : Nat)
    (e : inspect (fun _ a => a%2^k==w) m t z=true) (a : m+k≤n) :
    Seen (run x m) s (t+m) k w := by
  obtain ⟨r,b,f,q⟩ := inspected e s
  have j : b%2^k=w := beq_iff_eq.mp f
  have z : Gate.Match (run x m) s k (t+m) b := by
    intro i l
    rw [h.run m _ (by omega),q]
  exact low z (by omega) j

theorem Seed.repair (h : Seed x b p q) (a : allowed e u v=true)
    (r : result p q e u v=true) :
    Repair.Ready (path x (b-41) e u v 549) (b-205) := by
  have g := checked p q e u v
  rw [check,a,if_neg (by decide),if_pos r,Bool.and_eq_true] at g
  have l := inspectWord (k:=55) (w:=0x6f26a341940adb)
    (h.west e u v) 463 g.2 (by decide)
  have j : Seen (run (remaining x (b-41) e u v) 463) (b-164) 11 55 0x6f26a341940adb :=
    ⟨l.1.phase (by decide),l.2⟩
  have d := Train.slide (r:=12) (w:=0xb43a3761b3) j (by decide +kernel) (by decide)
  have z := (Repair.project (z:=Repair.feed) (n:=96) d (by decide) Repair.start).2
  rw [←run_add,show b-164-41=b-205 by omega] at z
  rw [show 549=53+(463+33) by decide,after53]
  exact z

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Ballot.Junction
