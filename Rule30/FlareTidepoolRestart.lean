import Rule30.FlareTidepoolFilm

/-! The stationary movie remains valid for every finite sequence
of admissible edits. No measurements made before an intervention
must be discarded. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Link
open DoubleRelay.Bobbin.Track.Quiet.Beam (veto)
open Pin.Passage (Verdict witness splice)
set_option Elab.async false
variable {X Y : Film} {w : Row} {a : Int} {d t u n k : Nat}

private theorem represent (z : ∀v,t≤v → Y v=run w v) (e : t≤u)
    (v : Nat) (l : u≤v) (b : Bool) :
    intervene Y u a b v=run (if b then witness w u a else w) v := by
  rw [intervene,if_neg (by omega),z u e]
  cases b
  · change run (run w u) (v-u)=run w v
    rw [←run_add,Nat.add_sub_of_le l]
  change run (veto w u a) (v-u)=run (witness w u a) v
  rw [←splice,←run_add,Nat.add_sub_of_le l]

theorem extend (h : Link X Y d t) (g : Recovery (d-t) u k a) (b : Bool) :
    Link (intervene X (t+u) a b) (intervene Y (t+u) (a+Pin.shift d 6) b)
      d (t+u+k) := by
  let a' := a+Pin.shift d 6
  let X' := intervene X (t+u) a b
  let Y' := intervene Y (t+u) a' b
  have e : t+u+k≤d := by have := h.early;have := g.early;omega
  have r : Free Y' (t+u+k) := restarted Y (t+u) k a' b
  have q : Joint (X' (t+u+k)) (Y' (t+u+k)) (Pin.shift d 6) (d-(t+u+k)) := by
    unfold X' Y' a'
    rw [h.source.edit,h.mounted.edit,show d-(t+u+k)=d-t-(u+k) by omega]
    exact h.valid.adjusted g b
  refine ⟨e,restarted X (t+u) k a b,r,q,?_⟩
  obtain ⟨w,z,m⟩ := h.agrees
  have f (v : Nat) (l : t+u≤v) := represent (a:=a') z (Nat.le_add_right t u) v l b
  refine ⟨if b then witness w (t+u) a' else w,fun v l => f v (by omega),?_⟩
  intro v
  by_cases c : t+u≤v
  · rw [f v c]
  have p := h.port
  have j := aperture r e q
  rw [z _ h.early] at p
  change Pin.Port (intervene Y (t+u) a' b d) (Pin.place d) at j
  rw [f _ (by omega)] at j
  rw [beforeEdit (by omega : v<t+u),m,
    (Pin.ready d).exterior p (by omega : v≤d) _ (by decide),
    (Pin.ready d).exterior j (by omega : v≤d) _ (by decide)]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Tidepool.Link
