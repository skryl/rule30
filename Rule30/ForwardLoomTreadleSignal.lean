import Rule30.ForwardLoomTreadleFeed

/-! Exactly one of four consecutive launches can cause the visible
defect. Their combined action on the station is the identity. -/
namespace Rule30.ForwardLoom.Treadle
open HiddenTile.Holly (Phase cost)
open HiddenTile.Holly.Home.Nine

theorem cut12 : ∀b e : Bool,(block b e).take 12=issue e := by decide +kernel
theorem cut15 : ∀b e : Bool,(block b e).take 15=issue e ++ gate := by decide +kernel
theorem cutting : ∀b e : Bool,∀p : Fin 4,
    (block b e).take (15+p.val)=(issue e ++ gate) ++ (lights b).take p.val ∧
      (block b e)[15+p.val]! = (lights b)[p.val]! := by decide +kernel

def hit (q : Four) (w : Stream) (n : Nat) := (history q w n).answer (w n)
def index (q : Four) (w : Stream) (n : Nat) := slot (out (history q w n) (w n))
def event (q : Four) (w : Stream) (n : Nat) := 29*n+(15+index q w n)
def dated (q : Four) (w : Stream) (m t : Nat) :=
  ∃n,m≤n ∧ hit q w n=true ∧ t=anchor (event q w n)

theorem position (q : Four) (w : Stream) (n : Nat) : index q w n<4 := bounded _

theorem enabled (q : Four) (w : Stream) (m n j : Nat) (l : j<29) :
    active (feed m w (29*n+j)) (label q w m (29*n+j)) ↔
      m≤n ∧ hit q w n=true ∧ j=15+index q w n := by
  rw [lookup m w n j l,inside _ _ _ _ _ (by omega),script]
  by_cases a : j<15 ∨ 19≤j
  · have g := clear (enable m n) (w n) ⟨j,l⟩ a
    have z := position q w n
    constructor
    · intro h
      have := h.1
      simp only at g
      omega
    rintro ⟨_,_,e⟩
    omega
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (show 15≤j by omega)
  let k : Fin 4 := ⟨p,by omega⟩
  obtain ⟨t,u⟩ := cutting (enable m n) (w n) k
  dsimp only [k] at t u
  rw [t,u,dist,dist,←word,←out,
    change (enable m n) (out _ _) k,high _ _,enable,decide_eq_true_eq]
  simp [k,hit,index]

theorem activeAt (q : Four) (w : Stream) (m k : Nat) :
    active (feed m w k) (label q w m k) ↔
      ∃n,m≤n ∧ hit q w n=true ∧ k=event q w n := by
  constructor
  · intro h
    let n := k/29
    have e : k=29*n+k%29 := by unfold n;omega
    rw [e] at h
    obtain ⟨l,r,s⟩ := (enabled q w m n (k%29) (by omega)).mp h
    exact ⟨n,l,r,by unfold event;omega⟩
  rintro ⟨n,l,r,f⟩
  rw [f,event]
  exact (enabled q w m n _ (by have := position q w n;omega)).mpr ⟨l,r,rfl⟩

theorem activeDate (q : Four) (w : Stream) (m t : Nat) :
    (∃k,t=anchor k ∧ active (feed m w k) (label q w m k)) ↔ dated q w m t := by
  constructor
  · rintro ⟨k,rfl,e⟩
    obtain ⟨n,a,b,he⟩ := (activeAt q w m k).mp e
    rw [he]
    exact ⟨n,a,b,rfl⟩
  rintro ⟨n,a,b,rfl⟩
  exact ⟨_,rfl,(activeAt q w m (event q w n)).mpr ⟨n,a,b,rfl⟩⟩

theorem Ready.alarm {x : Row} {q : Four} {w : Stream} {m : Nat}
    (g : Ready x q w m) (t : Nat) :
    (found x t ↔ dated q w m t) ∧ (detector.fires (run x t) ↔ dated q w m t) :=
  ⟨(Aligned.decode g t).trans (activeDate q w m t),
    (Aligned.detect g t).trans (activeDate q w m t)⟩

end Rule30.ForwardLoom.Treadle
