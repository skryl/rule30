import Rule30.HiddenTileTurnChain

/-! A fixed detector for arbitrary streams of unary Boolean maps.
The first symbol is a literal initial bit. Every subsequent pair
specifies a map. -/
namespace Rule30.HiddenTile.Turn
open Restart (Bits Past base install installed)
open Register (detector)

def first (k : Nat) := origin (margin k) k
def size (k : Nat) := extent (margin k) (duration k)

def board (b : Bool) (rs : List Command) : Row := fun i =>
  if i<first rs.length then chain (margin rs.length) rs i else b

theorem outer (b : Bool) (rs : List Command) : Past (board b rs) (base (size rs.length)) := by
  intro i hi
  rw [board,if_pos (by unfold first origin port Buffer.center at *;unfold base at hi;omega)]
  exact west _ _ i hi

def code (f : Bits → List Command) :=
  install (fun v => size (f v.tail).length)
    (fun v => first (f v.tail).length+1)
    (fun v => board (v.head?.getD false) (f v.tail))

theorem initial (f : Bits → List Command) (v : Bits) (b : Bool) :
    State ((code f).row (b::v)) (margin (f v).length) b (f v) := by
  have h := installed (size:=fun w => size (f w.tail).length)
    (endAt:=fun w => first (f w.tail).length+1)
    (row:=fun w => board (w.head?.getD false) (f w.tail))
    (w:=b::v) (outer b (f v))
  change ∀ i, i<first (f v).length+1 → (code f).row (b::v) i=board b (f v) i at h
  constructor
  · change (code f).row (b::v) (first (f v).length)=b
    rw [h _ (by omega),board,if_neg (by omega)]
  change ∀ i<first (f v).length, (code f).row (b::v) i=_
  intro i hi
  rw [h _ (by omega),board,if_pos hi]

theorem above (f : Bits → List Command) (v : Bits) (b : Bool) (i : Int)
    (h : first (f v).length<i) :
    (code f).row (b::v) i=Station.code.right.read (i-(first (f v).length+1)).toNat := by
  unfold code
  apply Register.abovePatch
  · exact h
  change 0≤first (f v).length+1
  unfold first origin port Buffer.center
  omega

theorem single (f : Bits → List Command) (v : Bits) (i : Int) :
    (code f).row (false::v) i≠(code f).row (true::v) i ↔ i=first (f v).length := by
  rcases Int.lt_trichotomy i (first (f v).length) with l|q|h
  · rw [(initial f v false).2 i l,(initial f v true).2 i l]
    simp [show i≠first (f v).length by omega]
  · rw [q,first,(initial f v false).1,(initial f v true).1];simp
  rw [above _ _ _ _ h,above _ _ _ _ h]
  simp [show i≠first (f v).length by omega]

theorem correct (f : Bits → List Command) (v : Bits) (b : Bool) (t : Nat) :
    detector.fires (run ((code f).row (b::v)) t) ↔
      t=read (f v).length ∧ applyAll b (f v)=true :=
  (initial f v b).correct (Nat.le_refl _) t

theorem eventually (f : Bits → List Command) (v : Bits) (b : Bool) :
    detector.eventually ((code f).row (b::v)) ↔ applyAll b (f v)=true := by
  constructor
  · rintro ⟨t,h⟩
    exact ((correct f v b t).mp h).2
  intro l
  exact ⟨_,(correct f v b _).mpr ⟨rfl,l⟩⟩

theorem bounds (f : Bits → List Command) (v : Bits) (b : Bool) :
    read (f v).length=5520+5926*(f v).length ∧
    ((code f).data (b::v)).length=23138+24623*(f v).length := by
  simp only [code,install,List.length_ofFn,List.tail_cons]
  unfold read size first origin port report extent Buffer.amount Buffer.duration
  unfold Buffer.endTime Buffer.spanTime Buffer.center duration margin base
  omega

end Rule30.HiddenTile.Turn
