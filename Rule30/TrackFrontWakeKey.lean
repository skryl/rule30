import Rule30.TrackFrontWake

namespace Rule30.TrackFront.Wake
open Rotor.Front.Pair.Compass.Queue.Flare
open QueueVeto.FuseTrack.History (Edge)
set_option maxRecDepth 4096
set_option Elab.async false
set_option maxHeartbeats 480000

variable {x : Row} {a d e i j p q m : Int} {t : Nat}

/-! A spatial 010 in the output forces a one immediately west of
the three sites in its predecessor. One more output cell then fixes
the next western predecessor bit. -/

def Key (x : Row) (i : Int) := x i=false ∧ x (i+1)=true ∧ x (i+2)=false

theorem unlock (h : Key (step x) i) : x (i-1)=true := by
  have b : ∀w u v r s : Bool,localRule w u v=false → localRule u v r=true →
      localRule v r s=false → w=true := by decide
  unfold Key step at h
  rw [Int.add_sub_cancel,show i+1+1=i+2 by omega,show i+2-1=i+1 by omega] at h
  exact b _ _ _ _ _ h.1 h.2.1 h.2.2

theorem copy (h : Tile x d e p) (l : d≤i) (r : i+2≤e) (g : Key x i) :
    Key x (i+p) := by
  rw [Key,show i+p+1=i+1+p by omega,show i+p+2=i+2+p by omega,
      h _ l (by omega),h _ (by omega) (by omega),h _ (by omega) r]
  exact g

theorem force (h : Tile (step x) d e p) (l : d≤i-1) (r : i+2≤e)
    (g : Key (step x) i) : Pair x (i-2) p := by
  have b := unlock (copy h (by omega) r g)
  rw [show i+p-1=i-1+p by omega] at b
  have v := h (i-1) l (by omega)
  rw [step,step,localRule,localRule,b,unlock g,Bool.true_or,Bool.true_or,
    show i-1+p-1=i-2+p by omega,show i-1-1=i-2 by omega] at v
  rw [Pair,show i-2+1=i-1 by omega,b,unlock g]
  exact ⟨(show ∀u v : Bool,(u ^^ true)=(v ^^ true) → u=v by decide) _ _ v,rfl⟩

theorem ahead (s : 0<p) (b : i≤e) (h : Tile x d (e+p+4) p)
    (l : d≤i) (g : Key x i) :
    ∃j, e+2≤j ∧ j≤e+2+p ∧ Key x j := by
  have w : ∀n : Nat, i+↑n≤e+2 → ∃j,i+↑n≤j ∧ j≤i+↑n+p ∧ Key x j := by
    intro n
    induction n with
    | zero => intro _;exact ⟨i,by omega,by omega,g⟩
    | succ n ih =>
      intro k
      obtain ⟨j,f,r,u⟩ := ih (by omega)
      by_cases c : i+↑(n+1:Nat)≤j
      · exact ⟨j,c,by omega,u⟩
      exact ⟨j+p,by omega,by omega,copy h (by omega) (by omega) u⟩
  have z := w (e+2-i).toNat (by omega)
  rw [show i+↑(e+2-i).toNat=e+2 by omega] at z
  exact z

private theorem keys : ∀v : Fin 143, ¬∀j : Fin 30,
    ¬(bit ((v.val:Int)-3-↑j.val)=false ∧ bit ((v.val:Int)-2-↑j.val)=true ∧
    bit ((v.val:Int)-1-↑j.val)=false) := by decide +kernel

theorem anchor (b : Base x a q) : ∃i,a-32≤i ∧ i≤a-3 ∧ Key x i := by
  let v : Fin 143 := ⟨(q%143).toNat,by omega⟩
  have h : (v.val:Int)=q%143 := by unfold v; simp; omega
  obtain ⟨j,c,f,g⟩ := Classical.not_forall.mp (keys v) |>.imp (fun _ => Classical.not_not.mp)
  refine ⟨a-3-↑j.val,by omega,by omega,?_⟩
  unfold Key
  rw [b _ (by omega),b _ (by omega),b _ (by omega)]
  exact ⟨(same (by omega)).trans c,(same (by omega)).trans f,(same (by omega)).trans g⟩

theorem fixed (s : 0<p) (b : Base (step x) a q) (l : d≤a-32) (r : a≤e)
    (h : Tile (step x) d (e+p+4) p) : Tile x (d-1) e p := by
  obtain ⟨i,g,f,c⟩ := anchor b
  obtain ⟨j,u,v,y⟩ := ahead s (by omega) h (by omega) c
  have z := force h (by omega) (by omega) y
  exact fun m t k => expand h z (by omega) m t (by omega)

end Rule30.TrackFront.Wake
