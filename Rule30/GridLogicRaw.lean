import Rule30.GridLogicScale

/-! Check a paired response with the first incoming literal zero.
Rightmost propagation then supplies the response for both settings. -/
namespace Rule30.Grid.Logic
open Wire (Digits)
open DelayWord (replace)

def PairCheck (p : Library) (s : Input) : Prop :=
  let r := result p s 39 48 3
  slice r 1=target s ∧ (slice r 0 ^^^ (slice r 1 ||| slice r 2))=target s

theorem base_case {p : Library} (verified : ∀ s,PairCheck p s)
    (k : Key) (s : Input) (w : Digits) :
    let x := board p 39 k s w
    run x 48 1=value k s ∧ run x 49 1=value k s := by
  have g := verified s
  unfold PairCheck at g
  dsimp only at g
  have r := high_bit _ _ k s w 48 3 1 (by decide) g.1
  have z := congrArg (fun a : Nat => a.testBit k.val) g.2
  dsimp only at z
  have f (i : Nat) (l : i<3) :
      (slice (result p s 39 48 3) i).testBit k.val=run (board p 39 k s w) 48 (↑i) := by
    rw [slice_bit _ _ _ _ w _ _ _ l,show -(↑(39:Nat):Int)-9+↑(48:Nat)=0 by decide,
      Int.zero_add]
  rw [Nat.testBit_xor,Nat.testBit_or,target_bit,f _ (by decide),f _ (by decide),
    f _ (by decide)] at z
  rw [show -(↑(39:Nat):Int)-9+↑(48:Nat)+↑(1:Nat)=1 by decide] at r
  exact ⟨r,z⟩

theorem above {p : Library} (k : Key) (s : Input) (w : Digits) :
    ∀ i> -48,board p 38 k s w i=board p 39 k s w i := by
  have a : Product.Same (tape p 38 k s w) (tape p 39 k s w) 39 := by
    intro i l
    simp only [tape,if_pos (show i≤38 by omega),if_pos (show i≤39 by omega)]
  intro i l
  apply Product.initial_prefix _ _ a
  rw [show Wire.Stream.beginTime 0=9 from rfl]
  omega

theorem side {p : Library} (k : Key) (s : Input) (w : Digits) (i : Int) (l : 0<i) :
    run (board p 38 k s w) 48 i=run (board p 39 k s w) 48 i :=
  light_cone (fun j a _ => above _ _ _ _ (by omega))

theorem raw_cell (p : Library) (k : Key) (s : Input) (w : Digits) :
    board p 38 k s w (-48)=w 0 ∧ board p 39 k s w (-48)=(p 38).testBit k.val := by
  have f (d : Nat) : board p d k s w (-48)=tape p d k s w 39 := by
    have q := Product.literal 0 (packet s) (tape p d k s w) 39
    dsimp only at q
    rw [show Wire.Stream.beginTime 0=9 from rfl,
        show -↑(9+39:Nat)=(-48:Int) by decide,
        show Wire.Beat.clock 0 (-48)=false by decide,Bool.false_xor] at q
    exact q
  rw [f,f]
  simp [tape]

theorem raw_pair {p : Library} (last : p 38=0) (verified : ∀ s,PairCheck p s)
    (k : Key) (s : Input) (w : Digits) :
    let x := board p 38 k s w
    run x 48 1=value k s ∧ run x 49 1=(value k s ^^ w 0) := by
  obtain ⟨a,b⟩ := base_case verified k s w
  have g := DelayWord.Ladder.toggle (above (p:=p) k s w) 49
  rw [Ruler.frame,Ruler.frame,show -48+↑(49:Nat)=(1:Int) by decide,b,
    (raw_cell p k s w).1,(raw_cell p k s w).2,last,Nat.zero_testBit,Bool.xor_false,
    Bool.xor_comm] at g
  exact ⟨(side k s w 1 (by decide)).trans a,g⟩

theorem active_count {p : Library} (h : threshold (low p) 16 8=Plan.Packed.ones lanes)
    (k : Key) (w : Digits) :
    8≤count (fun i => !run (board p 38 k (inputAt i) w) 48 2) 16 := by
  have eq : (fun i => !run (board p 38 k (inputAt i) w) 48 2)=
      fun i => !run (board p 39 k (inputAt i) w) 48 2 := by
    funext i
    rw [side k _ w _ (by decide)]
  rw [eq]
  exact counted p h k w

end Rule30.Grid.Logic
