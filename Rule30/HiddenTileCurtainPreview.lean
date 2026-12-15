import Rule30.HiddenTileCurtainTrain

/-!
Exact finite replay of a possibly enormous periodic seed. Keep one
query more than the desired observation horizon. The matching
suffix then reaches far enough west to contain every detector
light cone in the requested interval.
-/
namespace Rule30.HiddenTile.Curtain.Stream
open Restart (Bits gap)

def take (s : Program) : Nat → List Query
  | 0 => []
  | n+1 => s 0::take (next s) n

def preview (s : Program) (n : Nat) := (Curtain.code (fun _ => take s (n+1))).row []

theorem loadWide (s : Program) (i : Int) {x y : Row}
    (h : ∀ l, i+↑(delay s)≤l → x l=y l) : load s x i=load s y i := by
  unfold load plant
  split
  · rename_i low
    apply underEq _ _ _ _ (by unfold port at low;omega)
    intro r hr
    unfold model
    split
    · rename_i z
      exact underEq _ _ _ _ z (fun l p => h l (by unfold delay;omega))
    rfl
  rfl

theorem agreement (s : Program) (n : Nat) (i : Int) (lo : -170-↑(elapsed s n)≤i) :
    chain (take s (n+1)) i=material s i := by
  induction n generalizing s i with
  | zero =>
    rw [elapsed] at lo
    rw [take,chain,unfoldRow,load,plant,plant,if_neg (by unfold port time budget;omega),
      if_neg (by unfold port time budget;omega)]
  | succ n ih =>
    rw [elapsed] at lo
    rw [take,chain,unfoldRow]
    have e : width (take (next s) (n+1))=extent (next s) := by rw [take,width];rfl
    rw [e]
    exact loadWide s i (fun l h => ih _ _ (by omega))

theorem shown (s : Program) (n : Nat) (i : Int)
    (lo : -170-↑(elapsed s n)≤i) (hi : i<top (extent s)) :
    preview s n i=material s i := by
  have z : Curtain.State (take s (n+1)) (preview s n) :=
    Curtain.initial (fun _ => take s (n+1)) []
  rw [z i (by rw [take,width];exact hi)]
  exact agreement s n i lo

theorem seedEast (s : Program) (m : Nat) (v : Bits) (i : Int) (hi : top (extent s)≤i) :
    (seed s m).row v i=Station.code.right.read (i-top (extent s)).toNat := by
  rw [Encoding.row]
  dsimp only [seed]
  let a := base (material s) (level (elapsed s m)) (2*elapsed s m)
  have l : 0≤top (extent s) := by unfold top extent size;omega
  have q : a≤0 := by unfold a base level;omega
  split
  · rename_i h
    change i<a at h
    omega
  split
  · rename_i h
    rw [List.length_ofFn] at h
    change (i-a).toNat<(top (extent s)-a).toNat at h
    omega
  rw [List.length_ofFn]
  apply congrArg Station.code.right.read
  change (i-a).toNat-(top (extent s)-a).toNat=(i-top (extent s)).toNat
  omega

theorem previewEast (s : Program) (n : Nat) (i : Int) (hi : top (extent s)≤i) :
    preview s n i=Station.code.right.read (i-top (extent s)).toNat := by
  have z : width (take s (n+1))=extent s := by rw [take,width];rfl
  have e := Curtain.exterior (fun _ => take s (n+1)) [] i
  rw [z] at e
  exact e (by unfold top extent size;omega) hi

theorem replay {s : Program} {k m : Nat} (lt : k<m) (r : atQuery s m=atQuery s k)
    (n t : Nat) (ht : t≤elapsed s n) (i : Int) (hi : -170≤i) :
    run (preview s n) t i=run ((seed s m).row (s 0).word) t i := by
  have z := ready lt r (s 0).word rfl
  rw [plain] at z
  apply light_cone
  intro j l _
  by_cases b : j<top (extent s)
  · rw [shown s n j (by omega) b,z j b]
  rw [previewEast _ _ _ (by omega),seedEast _ _ _ _ (by omega)]

theorem independent {s : Program} {k m : Nat} (lt : k<m) (r : atQuery s m=atQuery s k)
    (u v : Bits) (b : Bool) (i : Int) (l : (u++b::v).length=(s 0).word.length) :
    let j := slot (u++b::v).length u.length
    (seed s m).row (u++b::v) i=
      if j≤i ∧ i<j+8280 then (Balance.block b).testBit (i-j).toNat
      else (seed s m).row (u++false::v) i := by
  dsimp only
  have z : (u++false::v).length=(s 0).word.length := by rw [←l];simp
  by_cases hi : i<top (extent s)
  · have e := prepared (ready lt r _ l)
    have f := prepared (ready lt r _ z)
    rw [nextInput,input] at e f
    exact Curtain.replace e f i (by rw [l];exact hi)
  have p := places (s 0).threshold u v b
  have q := (reach (s 0).threshold (u++b::v)).2.2
  unfold entry at q
  unfold extent at hi
  rw [l] at q
  have t : ¬(slot (u++b::v).length u.length≤i ∧ i<slot (u++b::v).length u.length+8280) := by
    rw [l] at p ⊢
    omega
  rw [if_neg t,seedEast _ _ _ _ (by unfold extent;omega),
    seedEast _ _ _ _ (by unfold extent;omega)]

end Rule30.HiddenTile.Curtain.Stream
