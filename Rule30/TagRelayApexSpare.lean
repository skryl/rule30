import Rule30.HiddenTileHollyApexClearResult

/-! At every pop of all three counter instructions, one ordinary label is unused. A cursor-dependent transposition reserves physical phase six to repair a completely blanked halt marker. -/
namespace Rule30.TagRelay.Apex
open HiddenTile.Holly.Home.Sixteen (Nibble Ready)

namespace Repeater.Spare
open Clear (live)
open Rule30.TagRelay.Sixteen.Switch (Table)
set_option maxRecDepth 6000
set_option maxHeartbeats 18000000
variable {x y : Row} {n k : Nat} {i : Nibble} {f : Feed} {m : Mask} {r : Active}

/-- Select a spare display label using only the program and the cursor.
The single increment exception uses the zero-head code, then vacant. -/
def spare (o : Op) (t : Nat) : Nibble :=
  if t=0 then 12 else if o=2 then
    if t=1 then 14 else ⟨(13-t)%16,by omega⟩
  else ⟨(24-t)%13,by omega⟩

theorem vacant (o : Op) (u : Fin 13) (r : Active) :
    spare o u.val≠stage o r u.val ∧ spare o u.val≠13 ∧ spare o u.val≠15 := by
  decide +revert +kernel

def swap (q v : Nibble) : Nibble := if v=6 then q else if v=q then 6 else v
def switch (f : Feed) (k : Nat) := swap (spare (f (k/13)) (k%13))

theorem inverseSwitch (f : Feed) (k : Nat) (v : Nibble) :
    switch f k (switch f k v)=v :=
  (by decide +kernel : ∀q v, swap q (swap q v)=v) _ _

theorem fixed (f : Feed) (k : Nat) : switch f k 13=13 ∧ switch f k 15=15 := by
  obtain ⟨_,u,v⟩ := vacant (f (k/13)) ⟨k%13,by omega⟩ 0
  dsimp only at u v
  simp [switch,swap,Ne.symm u,Ne.symm v]

def code (f : Feed) (m : Mask) (r : Active) (k : Nat) :=
  phase (switch f k (here f m r k))

theorem reserved (f : Feed) (m : Mask) (r : Active) (k : Nat) :
    code f m r k≠6 := by
  have w := vacant (f (k/13)) ⟨k%13,by omega⟩ (state f r (k/13))
  change spare _ _≠position f r k ∧ _ at w
  have a : spare (f (k/13)) (k%13)≠here f m r k := by
    rw [here,pending]
    split
    · exact w.2.1
    exact w.1
  exact (by decide +kernel : ∀q v : Nibble,q≠v → phase (swap q v)≠6) _ _ a

theorem armed (f : Feed) (m : Mask) (r : Active) (k : Nat) :
    code f m r k=5 ↔ queue f r k=[] ∧ m k=true := by
  rw [code,alarm,←hit]
  constructor
  · intro h
    simpa only [inverseSwitch,(fixed f k).2] using congrArg (switch f k) h
  intro h
  rw [h,(fixed f k).2]

def unpack (f : Feed) (k : Nat) (i : Nibble) := switch f k (value i)
theorem decode (f : Feed) (m : Mask) (r : Active) (k : Nat) :
    unpack f k (code f m r k)=here f m r k := by
  rw [unpack,code,inverse,inverseSwitch]

def command (f : Feed) (m : Mask) (k : Nat) : Table := fun i =>
  phase (switch f (k+1) (pending (m (k+1))
    (table f k (restore (unpack f k (if i=6 then 5 else i))))))

theorem alias (f : Feed) (m : Mask) (k : Nat) :
    command f m k 6=command f m k 5 := rfl

theorem produces (f : Feed) (m b : Mask) (r : Active) (k : Nat) :
    command f m k (code f b r k)=code f m r (k+1) := by
  rw [command,if_neg (reserved _ _ _ _),decode,(displayState f b r k).1,step]
  rfl

theorem delayed (f : Feed) (m b : Mask) (r : Active) (k : Nat) :
    (if b k then Clear.silence (code f m r (k+1)) else code f m r (k+1))=
      code f (live m b) r (k+1) := by
  rw [code,code,here,here,live]
  have w := fixed f (k+1)
  unfold switch at *
  exact (by decide +kernel : ∀q v : Nibble,∀a b : Bool,
    swap q 13=13 ∧ swap q 15=15 →
    (if b then Clear.silence (phase (swap q (pending a v))) else phase (swap q (pending a v)))=
      phase (swap q (pending (a && !b) v))) _ _ _ _ w

end Repeater.Spare


end Rule30.TagRelay.Apex
