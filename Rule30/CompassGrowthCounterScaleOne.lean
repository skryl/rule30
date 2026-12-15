import Rule30.CompassGrowthCounterScaleSwitch

/-!
When the alternate launch uses a ray above the selector, just one
site suffices to redirect two whole legs through the next X-zero.
The witness 3→4 uses the same active ray on both sides.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
open Ruler (frame same)
open Stop (odd)

theorem balances (m : Nat) (b : Bool) :
    report (returnTo (route m b) b)=
      ⟨if b then .correct else .testY,0,3*m/2⟩ := by
  cases b <;> simp [returnTo,report,route,backward]

def flip (m : Nat) := replace (post m (odd m)) (aux m) (odd m)

theorem single {m : Nat} (h : 0<m) :
    let z := frame (row (test m)) (lag m)
    flip m (aux m)=(!z (aux m)) ∧ (∀ i, i≠aux m → flip m i=z i) ∧
    ∀ i≥aux m, flip m i=post m (!odd m) i := by
  have a := (twin h (odd m)).2.2
  have b := (twin h (!odd m)).2.2
  have f : post m (odd m)=frame (row (test m)) (lag m) := by rw [post,canonical]
  dsimp only
  rw [←f,a,Bool.not_not]
  refine ⟨by simp [flip,replace],fun i e => by simp [flip,replace,e],?_⟩
  intro i hi
  by_cases e : i=aux m
  · rw [e,b,Bool.not_not];simp [flip,replace]
  rw [flip,replace,if_neg e]
  exact ((apart h (odd m)).2 i (by omega)).symm

structure Seen (z : Row) (p : Place) : Prop where
  valid : Valid p
  upper : ∀ i≥ray p.mass, z i=row p i

theorem Seen.readout {z : Row} {p : Place} (h : Seen z p) : read z p.mass=report p := by
  have a := (live h.valid).transfer h.upper
  rw [←Scale.readout h.valid,read,read,Stop.live_read _ a,
    Stop.live_read _ (live h.valid),h.upper _ (Int.le_refl _)]

def remaining : Place → Nat
  | .back m v => v+1+length m
  | .out m k => length m-k

theorem Seen.next {z : Row} {p : Place} (h : Seen z p) (u : 0<remaining p) :
    watch z p.mass=expect p ∧
      Seen (follow (z,p.mass)).1 (Scale.next p) ∧
      (follow (z,p.mass)).2=(Scale.next p).mass ∧
      remaining p=remaining (Scale.next p)+1 := by
  have a : done z p.mass=done (row p) p.mass := by
    rw [done,done,written,written,h.upper _ (Int.le_refl _),same h.upper _ _ (Int.le_refl _)]
  have b : (Scale.next p).mass=p.mass ∧ remaining p=remaining (Scale.next p)+1 := by
    cases p with
    | out m k =>
      change 0<length m-k at u
      rw [Scale.next,if_neg (by omega)]
      exact ⟨rfl,by simp only [remaining];omega⟩
    | back m v =>
      rw [Scale.next]
      split <;> simp [entry,remaining,Place.mass] <;> omega
  have w : watch z p.mass=watch (row p) p.mass := by
    rw [watch,watch,a,h.upper _ (Int.le_refl _),(trigger h.valid).1,(trigger h.valid).2.2.2]
    cases p with
    | out m k =>
      change 0<length m-k at u
      simp [Place.left,show ¬length m-k=0 by omega]
    | back m v => simp [Place.side]
  refine ⟨w.trans (observed h.valid),⟨fresh h.valid,?_⟩,?_,b.2⟩
  · intro i hi
    rw [b.1] at hi
    simp only [follow,w,(route_live h.valid).2]
    rw [same h.upper _ _ hi,(step h.valid).2.2]
  simp only [follow,w,(route_live h.valid).1]

theorem Seen.keep {z : Row} {p : Place} (h : Seen z p) {k : Nat} (u : k≤remaining p) :
    let s := iterateSource follow (z,p.mass) k
    let q := visit p k
    s.2=q.mass ∧ read s.1 s.2=report q := by
  induction k generalizing z p with
  | zero => exact ⟨rfl,h.readout⟩
  | succ k ih =>
    obtain ⟨_,g,b,e⟩ := h.next (by omega)
    have t : follow (z,p.mass)=((follow (z,p.mass)).1,(Scale.next p).mass) :=
      Prod.ext rfl b
    dsimp only [visit]
    rw [iterateSource,t]
    exact ih g (by omega)

theorem reroute {m : Nat} (h : 2≤m) (a : aux m<ray (route m (!odd m))) :
    let b := !odd m
    let n := route m b
    let p := returnTo n b
    let u := resume (flip m) m
    u.2=n ∧ ∀ k≤remaining p,
      let s := iterateSource follow u k
      s.2=(visit p k).mass ∧
      read s.1 s.2=iterateSource (Two.step (program false)) (report p) k := by
  let b := !odd m
  let n := route m b
  let p := returnTo n b
  let u := resume (flip m) m
  have e : 0<m := by omega
  have hi : ∀ i≥aux m, flip m i=post m b i := (single e).2.2
  have v : Valid p := room (Nat.lt_trans e (room_both h b).1) b
  have c : u.2=n := by
    change (resume (flip m) m).2=_
    simp only [resume,hi _ (Int.le_refl _)]
    exact congrArg Prod.snd (resume_at h b).1
  have g : Seen u.1 p := by
    refine ⟨v,?_⟩
    intro i l
    change ray (route m (!odd m))≤i at l
    have raw := congrArg Prod.fst (resume_at h b).1
    change (resume (post m b) m).1=row p at raw
    rw [←raw]
    change (resume (flip m) m).1 i=_
    simp only [resume,hi _ (Int.le_refl _)]
    exact same hi _ _ (by omega)
  refine ⟨c,?_⟩
  intro k hk
  obtain ⟨r,d⟩ := g.keep hk
  have f := (traces v k).2.2.2
  have j : (u.1,p.mass)=u := Prod.ext rfl c.symm
  rw [j] at r d
  exact ⟨r,d.trans f⟩

/-- From the actual scale-three test the unedited selector chooses
correction at five. Flip just the written bit and read both the copy
of four Y to X and the full expansion to the X-zero at six Y. -/
theorem three :
    let m := 3
    let z := frame (row (test m)) (lag m)
    let i := aux m
    let u := resume (flip m) m
    (resume z m).2=5 ∧ u.2=4 ∧ flip m i=(!z i) ∧ (∀ j, j≠i → flip m j=z j) ∧
      (∀ k≤19, let s := iterateSource follow u k
               read s.1 s.2=iterateSource (Two.step (program false)) ⟨.testY,0,4⟩ k) := by
  have a : aux 3<ray (route 3 (!odd 3)) :=
    (sheet 3).d.tape.decreasing (Nat.lt_succ_self 0)
  have c := reroute (m:=3) (by decide) a
  have e := single (m:=3) (by decide)
  have d := (resume_at (m:=3) (by decide) true).1
  have f : post 3 true=frame (row (test 3)) (lag 3) := by
    change post 3 (odd 3)=_
    rw [post,canonical]
  rw [f] at d
  exact ⟨congrArg Prod.snd d,c.1,e.1,e.2.1,fun k hk => (c.2 k hk).2⟩

theorem endpoints :
    let z := frame (row (test 3)) (lag 3)
    let a := resume z 3
    let b := resume (flip 3) 3
    let e := iterateSource follow b 19
    read a.1 a.2=⟨.correct,0,4⟩ ∧ read b.1 b.2=⟨.testY,0,4⟩ ∧
      read e.1 e.2=⟨.evenX,0,6⟩ := by
  have f : post 3 true=frame (row (test 3)) (lag 3) := by
    change post 3 (odd 3)=_
    rw [post,canonical]
  have d := (resume_at (m:=3) (by decide) true).1
  rw [f] at d
  have g := three.2.2.2.2
  refine ⟨?_,g 0 (by decide),g 19 (by decide)⟩
  dsimp only
  rw [d]
  have v := readout (room (show 0<route 3 true by decide) true)
  rw [balances,if_pos rfl,show (3:Nat)*3/2=4 by decide,
    show (returnTo (route 3 true) true).mass=route 3 true from rfl] at v
  dsimp only
  exact v

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Scale
