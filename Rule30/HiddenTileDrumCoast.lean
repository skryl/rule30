import Rule30.HiddenTileDrumQueue
import Rule30.CompassQueueFlareCoastDrum

/-! A passing Drum prelude keeps the eastern rays cold in a
smaller time interval, using the Flare Coast certificate. -/
namespace Rule30.HiddenTile.Drum
open Rotor.Front.Pair.Compass.Queue.Flare.Coast (drumBit drumSame drumCone)
open Ruler (frame)

theorem phaseMatch : ∀ i : Fin 91, drumBit i.val=field i.val i.val := by decide +kernel

theorem reading (r : Int) (t : Nat) :
    drumBit (35*r+↑t)=field t (r+↑t) := by
  let k := ((35*r+↑t)%91).toNat
  have q : (↑k:Int)%91=(35*r+↑t)%91 := by unfold k;omega
  have z : drumBit k=field k k := phaseMatch ⟨k,by unfold k;omega⟩
  exact (drumSame q.symm).trans (z.trans (congruent (by omega)))

def alike (u v : Int) : Nat → Bool
  | 0 => false
  | n+1 => drumBit (u+↑n)==drumBit (v+↑n) || alike u v n

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 5000 in
theorem coincide : ∀ a b : Fin 91, alike a.val b.val 18=true := by decide +kernel

theorem alike.spec {u v : Int} {n : Nat} (q : alike u v n=true) :
    ∃ j<n, drumBit (u+↑j)=drumBit (v+↑j) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [alike,Bool.or_eq_true,beq_iff_eq] at q
    rcases q with a|b
    · exact ⟨n,by omega,a⟩
    obtain ⟨j,l,e⟩ := ih b
    exact ⟨j,by omega,e⟩

theorem matched (u v : Int) :
    ∃ j : Nat, j<18 ∧ drumBit (u+↑j)=drumBit (v+↑j) := by
  let a : Fin 91 := ⟨(u%91).toNat,by omega⟩
  let b : Fin 91 := ⟨(v%91).toNat,by omega⟩
  obtain ⟨j,l,e⟩ := alike.spec (coincide a b)
  have p : (↑a.val:Int)=u%91 := by dsimp [a];omega
  have q : (↑b.val:Int)=v%91 := by dsimp [b];omega
  exact ⟨j,l,(drumSame (by omega)).trans (e.trans (drumSame (by omega)))⟩

variable {x : Row} {a : Path} {t s : Nat}

theorem Until.line (h : Until x a t) {r : Int} (z : r<↑(a t)-↑t) (l : s≤t) :
    frame x s r=drumBit (35*r+↑s) := by
  have u : Until x a s := ⟨h.1,fun i p => h.2 _ (by omega)⟩
  have q := h.distance l
  rw [reading,frame,u.cut _ (by omega)]

theorem Until.cone (h : Until x a t) (k : Nat) (l : 26*k≤s) (g : s+14*k≤t) :
    let r := (↑(a t):Int)-↑t-1+↑k
    frame x s r=drumBit (35*r+↑s) := by
  let b : Int := ↑(a t)-↑t
  have z := drumCone (x:=x) (r:=b) (p:=35*b) (A:=0) (B:=t) (by
    intro i _ hi
    rw [h.line (r:=b-2) (by unfold b;omega) hi,h.line (r:=b-1) (by unfold b;omega) hi,
      show 35*(b-2)+↑i=35*b+↑i-70 by omega,show 35*(b-1)+↑i=35*b+↑i-35 by omega]
    exact ⟨rfl,rfl⟩) k s (by omega) g
  rw [show 35*b-35+35*↑k+↑s=35*(b-1+↑k)+↑s by omega] at z
  exact z

theorem Until.clearance {r : Int} {p : Nat} (h : Until x a t)
    (rev : Reverses x r p) (west : ↑(a t)-↑t≤r) :
    (↑t:Int)<↑p+40*(r-(↑(a t)-↑t))+57 := by
  apply Int.lt_of_not_ge
  intro f
  let k := (r+1-(↑(a t)-↑t)).toNat
  have y : (↑(a t):Int)-↑t-1+↑k=r := by unfold k;omega
  obtain ⟨j,l,e⟩ := matched (35*r+↑(26*k)) (35*r+↑(26*k)+↑p)
  let s := 26*k+j
  have g : 26*k≤s := by unfold s;omega
  have q : s+p+14*k≤t := by unfold s;omega
  have c := h.cone (s:=s) k g (by omega)
  have d := h.cone (s:=s+p) k (by omega) q
  dsimp only at c d
  rw [y] at c d
  rw [show 35*r+↑(26*k)+↑j=35*r+↑s by unfold s;omega,
    show 35*r+↑(26*k)+↑p+↑j=35*r+↑(s+p) by unfold s;omega] at e
  exact rev s (d.trans (e.symm.trans c.symm))

end Rule30.HiddenTile.Drum
