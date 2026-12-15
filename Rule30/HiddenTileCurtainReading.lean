import Rule30.HiddenTileCurtainSigns

/-!
Exact first-hit time. Skip all comparisons that met their threshold
and add their full handoff durations. At the first shortfall, the
pulse arrives at the detector before any earlier contact is possible.
-/
namespace Rule30.HiddenTile.Curtain
open Ruler (frame)
open Pace Pace.Piece
open Restart (Bits gap)
open Balance (tail blanks)

variable {x : Row} {k t d : Nat} {w : Bits}

theorem Linked.early (a : Linked x k w) (h : w.count true<k) (ht : t<arrival w) :
    ¬detector.fires (run x t) := by
  obtain ⟨y,p,c⟩ := a
  intro f
  have z : Strip (frame y t) (-12-↑t) 13 Pace.mark := by
    intro i hi
    rw [←Ruler.same c t _ (by unfold port time arrival at *;omega)]
    exact narrow f i hi
  let m := 17*(w.count true+1)
  let route := padding w.length++Balance.payload w
  have seq : pieces k w=route++(blanks m++(blanks (17*k-m)++tail)) := by
    rw [covered h,part,Balance.part]
    simp only [List.append_assoc,route,m]
  rw [seq] at p
  have full := p.hot
  have cost : ticks route=116*budget w.length+7140*w.length+170*w.count true := by
    unfold route
    rw [ticks_append,(padded _).2.1,Balance.payload,Pace.duration,
      (Balance.ten_size _).1,(Balance.ten_size _).2]
    omega
  have dist : entry (size w.length)-↑(Pace.width route)+↑(ticks route)= -12+10*↑m := by
    rw [cost]
    unfold route
    rw [width_append,(Balance.spanOf _).1,(padded _).1]
    unfold entry top size m
    omega
  by_cases early : t<ticks route
  · obtain ⟨j,q,r,v,b,u,_⟩ := full.slice t early
    apply v.clear (-12-↑t) _ _ z
    · rw [width_append,width_append,(Balance.plain _).1];omega
    unfold m at *;omega
  have extra : ∃ bs, blanks (17*k-m)++tail=middle::bs := by
    generalize 17*k-m=n
    cases n with
    | zero => exact ⟨[middle,middle],rfl⟩
    | succ n => exact ⟨blanks n++tail,by simp only [blanks,List.replicate_succ,List.cons_append]⟩
  obtain ⟨bs,r⟩ := extra
  rw [r] at full
  have e := Balance.noMid full.travel (t:=t-ticks route) (by unfold m arrival at *;omega)
  rw [←Ruler.add,show ticks route+(t-ticks route)=t by omega,
    show entry (size w.length)-↑(Pace.width route)-10*↑m-↑(t-ticks route)=
      -12-↑t by omega] at e
  exact e z

def firstAt (x : Row) (t : Nat) :=
  detector.fires (run x t) ∧ ∀ u, detector.fires (run x u) → t≤u

def report : List Query → Option Nat
  | [] => none
  | a::rs => if a.word.count true<a.threshold then some (arrival a.word)
    else (report rs).map (fun u => time a.threshold a.word.length+gap (Curtain.width rs)+u)

theorem resume (h : ∀ r, r<d → ¬detector.fires (run x r)) :
    firstAt x t ↔ ∃ u, t=d+u ∧ firstAt (run x d) u := by
  constructor
  · rintro ⟨a,b⟩
    have l : d≤t := Nat.le_of_not_gt fun g => h t g a
    refine ⟨t-d,by omega,?_,?_⟩
    · rwa [←run_add,Nat.add_sub_of_le l]
    intro q g
    rw [←run_add] at g
    have := b _ g
    omega
  rintro ⟨u,rfl,g,f⟩
  refine ⟨by rwa [run_add],?_⟩
  intro q a
  have l : d≤q := Nat.le_of_not_gt fun z => h q z a
  have z := f (q-d) (by rwa [←run_add,Nat.add_sub_of_le l])
  omega

theorem reading (rs : List Query) (s : State rs x) (t : Nat) :
    firstAt x t ↔ report rs=some t := by
  induction rs generalizing x t with
  | nil => exact iff_of_false (fun h => blank s _ h.1) (by simp [report])
  | cons a rs ih =>
    have r := ready s
    rw [report]
    split
    · rename_i h
      have e := r.high.hit h
      constructor
      · rintro ⟨f,g⟩
        exact congrArg some (Nat.le_antisymm
          (Nat.le_of_not_gt fun l => r.high.early h l f) (g _ e))
      intro l
      rw [←Option.some.inj l]
      exact ⟨e,fun _ f => Nat.le_of_not_gt fun l => r.high.early h l f⟩
    rename_i h
    have u := Nat.le_of_not_lt h
    have g : State rs (run x (time a.threshold a.word.length+gap (Curtain.width rs))) :=
      r.restart u
    rw [resume (fun _ ht => r.hold u (validChain rs) ht)]
    simp only [ih g]
    cases report rs <;> simp [eq_comm]

theorem firstReport (jobs : Bits → List Query) (w : Bits) (t : Nat) :
    firstAt ((code jobs).row w) t ↔ report (jobs w)=some t :=
  reading _ (initial jobs w) t

theorem deadline (rs : List Query) (h : report rs=some t) : t<duration rs := by
  induction rs generalizing t with
  | nil => simp [report] at h
  | cons a rs ih =>
    rw [duration]
    rw [report] at h
    split at h
    · rw [←Option.some.inj h]
      unfold arrival time
      omega
    cases e : report rs with
    | none => simp [e] at h
    | some q =>
      rw [e] at h
      have := ih e
      rw [←Option.some.inj h]
      dsimp only
      omega

theorem firstExists (h : detector.eventually x) : ∃ u, firstAt x u := by
  obtain ⟨u,g⟩ := h
  induction u using Nat.strongRecOn with
  | ind u ih =>
    by_cases e : ∃ v<u, detector.fires (run x v)
    · obtain ⟨v,l,f⟩ := e
      exact ih v l f
    exact ⟨u,g,fun v a => Nat.le_of_not_gt fun l => e ⟨v,l,a⟩⟩

theorem finite (fields : Bits → Fields) (w : Bits) :
    detector.eventually ((signed fields).row w) ↔
    ∃ u<127+55000*(fields w).flatten.length, detector.fires (run ((signed fields).row w) u) := by
  constructor
  · intro h
    obtain ⟨u,f⟩ := firstExists h
    have z := deadline (questions (fields w))
      ((firstReport (fun w => questions (fields w)) w _).mp f)
    have := cost (fields w)
    exact ⟨_,by omega,f.1⟩
  rintro ⟨u,_,g⟩
  exact ⟨u,g⟩

end Rule30.HiddenTile.Curtain
