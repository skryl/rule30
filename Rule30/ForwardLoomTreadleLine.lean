import Rule30.ForwardLoomTreadleRead
import Rule30.ForwardLoomBraidScanPatch

/-! Start from a word independent of the input. The first four raw
commands prime the machine. Every subsequent command completes one
more cell of the second Rule 110 update. -/
namespace Rule30.ForwardLoom.Treadle
open HiddenTile.Holly.Home.Nine
open Braid.Scan (rule110 step110)

def raw (v : Row) (j : Int) : Stream := fun k => v (j+↑k-2)
def Line (x v : Row) (j : Int) := Ready x empty (raw v j) 4

theorem window (q : Four) (w : Stream) (k : Nat) :
    history q w (k+4)=⟨w k,w (k+1),w (k+2),w (k+3)⟩ := rfl

theorem first (v : Row) (j : Int) (k : Nat) :
    let z := history empty (raw v j) (k+4)
    z.old=step110 v (j+↑k-1) ∧ z.young=step110 v (j+↑k) ∧
      z.fresh (raw v j (k+4))=step110 v (j+↑k+1) := by
  dsimp only
  rw [window]
  dsimp only [Four.old,Four.young,Four.fresh,step110,raw]
  exact ⟨by congr 2 <;> omega,by congr 2 <;> omega,by congr 2 <;> omega⟩

theorem second (v : Row) (j : Int) (k : Nat) :
    hit empty (raw v j) (k+4)=step110 (step110 v) (j+↑k) := by
  obtain ⟨a,b,c⟩ := first v j k
  rw [hit,Four.answer,a,b,c];rfl

variable {x v : Row} {j : Int}

theorem Line.row (g : Line x v j) (k : Nat) :
    let t := 356323*(k+4)
    run x t 7=step110 v (j+↑k-1) ∧
    (!run x t 4)=step110 v (j+↑k) ∧
    run x (t+147444) 7=step110 v (j+↑k+1) ∧
    (!run x (t+184305) 4)=step110 (step110 v) (j+↑k) := by
  obtain ⟨a,b,c⟩ := first v j k
  obtain ⟨u,w,_⟩ := Ready.entrance g (k+4)
  obtain ⟨l,r,_⟩ := Ready.write g (k+4)
  exact ⟨u.trans a,w.trans b,l.trans c,r.trans (second _ _ _)⟩

theorem Line.mark (g : Line x v j) (k : Nat) :
    let t := anchor (event empty (raw v j) (k+4))
    (found x t ↔ step110 (step110 v) (j+↑k)=true) ∧
    (detector.fires (run x t) ↔ step110 (step110 v) (j+↑k)=true) ∧
    (run x (t+486) sensor=false ↔ step110 (step110 v) (j+↑k)=true) := by
  let w := raw v j
  let n := k+4
  let p := index empty w n
  let t := anchor (event empty w n)
  have e : t+486=356323*n+185743+12287*p := by
    unfold t anchor period event p;omega
  have h : dated empty w 4 t ↔ hit empty w n=true := by
    constructor
    · rintro ⟨m,_,a,b⟩
      have u := position empty w n
      have l := position empty w m
      unfold t anchor period event at b
      rwa [show n=m by omega]
    exact fun h => ⟨n,by unfold n;omega,h,rfl⟩
  obtain ⟨a,b⟩ := Ready.alarm g t
  have d := Ready.level g n p (by unfold n;omega) (position _ _ _)
  rw [←e] at d
  have z : p=index empty w n := rfl
  rw [←second]
  exact ⟨a.trans h,b.trans h,d.trans ⟨And.left,fun u => ⟨u,z⟩⟩⟩

theorem repeats {w : Stream} {n p : Nat} (m : Nat) (l : 0<p)
    (h : ∀k,n≤k → w (k+p)=w k) :
    Repeats (feed m w) (29*max n m) (29*p) := by
  refine ⟨by omega,fun k u => ?_⟩
  rw [feed,feed,show (k+29*p)/29=k/29+p by omega,show (k+29*p)%29=k%29 by omega,
    script,script,h _ (by omega),enable,enable,decide_eq_true (by omega),decide_eq_true (by omega)]

theorem periodic {w : Stream} {n p : Nat} (m : Nat) (l : 0<p)
    (h : ∀k,n≤k → w (k+p)=w k) :
    ∃e : Encoding,∀q : Four,Ready (e.row (List.replicate (station q).val false)) q w m := by
  obtain ⟨a,d,u,_,g⟩ := recurring (repeats m l h)
  refine ⟨install (feed m w) a d u,fun q => ?_⟩
  have z := g (List.replicate (station q).val false)
  rwa [reads] at z

end Rule30.ForwardLoom.Treadle
