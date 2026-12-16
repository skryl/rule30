import Rule30.PentaMatchBootFit

/-! No provided length. The first two physical probes find the start.
Both generated heads then have identical locations and dates across
the two jobs, yet the second one has opposite values. -/
namespace Rule30.Penta.Match.Boot
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 4000000

def raw (b : Bool) := Veil.Boot.board q (input b)

theorem actual (b : Bool) : raw b=q.stream (phase b) := by
  rw [raw,Veil.Boot.board,fitted]

def calendar (b : Bool) : Nat → Nat
  | 0 => 18
  | 1 => if b then 19 else 3475
  | 2 => 3483
  | _ => 3547

private theorem number (b : Bool) (M : Veil.Key) (u : M 2=false) (v : M 3=b)
    (i : Fin 4) : Veil.face 2 i.val M (tape b i.val)=calendar b i.val := by
  rcases i with ⟨_|_|_|_|i,h⟩
  · exact Veil.begin_at M (input b)
  · cases b
    · change 3+8*(2+8*((if false=M 2 then 6 else 4)+
        8*((if false=M 3 then 6 else 4)+8*0)))=3475
      rw [u,v];rfl
    rfl
  · rw [(born b).1]
    change 3+8*(3+8*((if false=M 2 then 6 else 4)+
      8*((if b=M 3 then 6 else 4)+8*0)))=3483
    rw [u,v];cases b <;> rfl
  · rw [(born b).2.1]
    change 3+8*(3+8*(7+8*((if b=M 3 then 6 else 4)+8*0)))=3547
    rw [v];cases b <;> rfl
  omega

theorem date (b : Bool) (i : Fin 4) :
    Veil.Boot.walk program q (raw b) (2+i.val)=calendar b i.val := by
  have v := (Veil.certified program q (input b) (Veil.Boot.known q (input b))
    i.val (Veil.earlier_live program _ _ (active b i))).2
  have h := (Veil.Boot.hit program q (input b) i.val (active b i)).1
  have z := h.trans v
  rw [fitted] at z
  exact z.trans (number b (key b) (masks b 2) (masks b 3) i)

theorem cursor (b : Bool) (i : Fin 4) : Veil.cursor (calendar b i.val)=i.val := by
  rw [←date]
  exact (Veil.Boot.observe program q (input b) _ (active b i)).2.1

def epoch (b : Bool) (k : Nat) := 32*(calendar b k+8^k)
def site (b : Bool) (k : Nat) : Int := ↑(epoch b k)-↑(dist k)

theorem sample (b : Bool) (i : Fin 4) :
    run (raw b) (epoch b i.val) (site b i.val)=(tape b i.val).head?.getD false := by
  have h : Veil.head q (raw b) (Veil.Boot.walk program q (raw b) (2+i.val))=
      (tape b i.val).head?.getD false :=
    (Veil.Boot.observe program q (input b) _ (active b i)).2.2
  rw [date,Veil.literal,Veil.readAt,cursor,stepSize,taps i] at h
  rw [site,Int.sub_eq_add_neg,Int.add_comm]
  exact h

theorem same (b : Bool) : run (raw b) 129888 129849=b := by
  have z : run (raw b) (epoch b 3) (site b 3)=(tape b 3).head?.getD false:=sample b 3
  have e : (tape b 3).head?.getD false=b := by rw [(born b).2.1];rfl
  have a : epoch b 3=129888 := by cases b <;> decide +kernel
  have d : site b 3=129849 := by cases b <;> decide +kernel
  rw [e,a,d] at z
  exact z

end Rule30.Penta.Match.Boot
