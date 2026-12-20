import Rule30.TrackSpoolSpindleAxleDialMeterEvent

/-!
No earlier detector word is introduced even by the one-cell intervention
during the computation. The first event is retimed by that actual edit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter
open Ruler (frame)
open Bank (Boot)
set_option maxHeartbeats 1500000
set_option maxRecDepth 6700

variable {x : Row} {j z : Int} {t s u T L : Nat} {b d f : Bool} {p v : Program}

theorem silent (h : Holds x j t) (e : Border x j) (y : Row) (a : Nat) :
    Quiet (install x y j a) j t := by
  have l : 12*(t/12)=t := by have := h.aligned;omega
  have c : Clock (install x y j a) j (t/12) := by
    have q := h
    rw [←l] at q
    intro k d i p
    rw [preserved _ _ _ _ _ _ (by omega)]
    exact q.clock e k d i p
  have u := prior (installed _ _ _ _) c
  rwa [l] at u

theorem changed (h : Holds x j (u+s)) (l : Border x j) (r : j+2*↑s≤z)
    (d : Input (frame (edit x u z) s) j t b) (y : Row) (a : Nat) :
    First (edit (install x y j a) u z) j (s+t+27) (digit (a+(u+s+t)/12)) b := by
  have g := history h l y a
  have m : Head (frame (edit (install x y j a) u z) s) j (digit (a+(u+s)/12)) := by
    intro i p
    rw [behind _ _ _ _ (by omega)]
    exact g i p
  have eq : Agree (install x y j a) x (j-24) := by
    intro i l
    rw [install,if_neg (by omega),if_neg (by omega)]
  rw [Nat.add_assoc,show a+(u+s+t)/12=a+(u+s)/12+t/12 by have := h.aligned;omega]
  apply combine _ (event d ((joint eq (by omega)).front s) m)
  intro i w n c hit
  apply silent h l y a (u+i) (by omega) n c
  intro k q
  rw [hit k q,behind _ _ _ _ (by omega)]

theorem triggerAt (h : Boot x T L b) (g : 24≤cells v)
    (e : finish (path p v (!d)) (key b)=Ruler.pulse (!f)) (y : Row) (a : Nat) :
    let t := total T b (path p v (!d))
    let s := whenAt T p b
    let z := edit (board x y T (path p v d) a) s (spot T p)
    First z (stop T (path p v d)) (t-s+27) (digit (a+t/12)) f := by
  obtain ⟨hh,w,term⟩ := detour h g e
  dsimp only
  rw [(scoring T p v b (!d)).2.1,show whenAt T p b+67+time v (leaving p b (!d))-whenAt T p b=
    67+time v (leaving p b (!d)) by omega]
  exact changed hh (head x T _) w term y a

theorem firstChange (h : Boot x T L b) (y : Row) (p : ListOf) (e : Order) (w : ListOf) :
    let v := p++flipped e::w
    let z := altered (prepared x y T (p++e::w)) T p b
    First z (address T v.length) (arrive T v b-(dateAt T p b+821)+27)
      (mod4 (count v b)) (value v b) := by
  let v := p++flipped e::w
  have l : v.length=(p++e::w).length := by unfold v;simp
  obtain ⟨g,a,t,u,s⟩ := factors T p e w b
  obtain ⟨m,r⟩ := paths p e w
  obtain ⟨_,out,_⟩ := terminal v T b
  have v' : plan v=path (left p e) (right e w) (!e.1.2) := r
  rw [v'] at out
  have z := triggerAt h g out y (phase T v.length)
  dsimp only at z
  rw [←m,←v',a,u,←arrive,residue,(terminal (p++e::w) T b).1,←l] at z
  have eq : prepared x y T (p++e::w)=board x y T (plan (p++e::w)) (phase T v.length) :=
    by rw [prepared,l]
  rw [eq]
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter
