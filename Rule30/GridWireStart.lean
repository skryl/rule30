import Rule30.GridWireCount

/-!
An installation contains a six-cell counter, an unmodified trailing
tape and a clear gap. The gap length sets the number of updates. A
fixed detector finds the arrival without consulting this length.
-/
namespace Rule30.Grid.Wire.Count
open DelayWord

def background := row (fun _ => false)
def origin (n : Nat) := site (2*n)
def start (n : Nat) (a : Bits) (w : Digits) : Row := fun i =>
  if origin n<i then background i
  else if i=origin n then true
  else if i=origin n-1 then true
  else if i=origin n-2 then a.b
  else if i=origin n-3 then true
  else if i=origin n-4 then a.c
  else if i=origin n-5 then a.d
  else w (origin n-6-i).toNat

theorem east (i : Int) (l : i≤ -30) : background i=pad i := by
  rw [background,row,if_pos l,pad]
  split <;> simp_all

theorem ahead (n : Nat) (a : Bits) (w : Digits) (i : Int) (l : origin n<i) :
    start n a w i=background i := by rw [start,if_pos l]

theorem trailing (n : Nat) (a : Bits) (w : Digits) (i : Int) (l : i≤origin n-6) :
    start n a w i=w (origin n-6-i).toNat := by
  unfold start
  repeat' rw [if_neg (by omega)]

theorem literal (n : Nat) (a : Bits) (w : Digits) (k : Nat) :
    start n a w (origin n-6-↑k)=w k := by
  rw [trailing _ _ _ _ (by omega),show (origin n-6-(origin n-6-↑k)).toNat=k by omega]

theorem unchanged (n : Nat) (a : Bits) (w : Digits) :
    Five.Tape.footer (start n a w) := by
  intro i l
  rw [ahead _ _ _ _ (by unfold origin site;omega)]
  exact foot _ i l

theorem ready (n : Nat) (a : Bits) (w : Digits) : Ready (start n a w) 0 n a := by
  constructor
  · intro i l u
    rw [Nat.zero_add] at l
    rw [ahead _ _ _ _ l,east _ (by unfold site at u;omega)]
  rw [Nat.zero_add]
  change read (start n a w) (origin n)=code a
  have e (r : Int) :
      let x : Row := fun i =>
        if r<i then background i
        else if i=r then true
        else if i=r-1 then true
        else if i=r-2 then a.b
        else if i=r-3 then true
        else if i=r-4 then a.c
        else if i=r-5 then a.d
        else w (r-6-i).toNat
      read x r=code a := by
    simp (disch := omega) only [read,code,if_pos,if_neg,ite_true]
  exact e _

theorem arrival (n : Nat) (a : Bits) (w : Digits) :
    first (start n a w) (-31) (4*n) ∧
      read (run (start n a w) (4*n)) (-31)=code (turns a n) ∧
      value (data (read (run (start n a w) (4*n)) (-31)))=(value a+7*n)%8 :=
  receive (ready n a w)

/-- A single raw arrival and the five adjacent cells suffice. -/
def alarm (x : Row) (v : Nat) :=
  ∃ t,first x (-31) t ∧ value (data (read (run x t) (-31)))=v

theorem unique {x : Row} {i : Int} {t u : Nat} (h : first x i t) (g : first x i u) :
    t=u := by
  have a : ¬t<u := fun l => by have p := h.1;rw [g.2 _ l] at p;contradiction
  have b : ¬u<t := fun l => by have p := g.1;rw [h.2 _ l] at p;contradiction
  omega

theorem reports (n : Nat) (a : Bits) (w : Digits) (v : Nat) :
    alarm (start n a w) v ↔ (value a+7*n)%8=v := by
  obtain ⟨f,_,r⟩ := arrival n a w
  constructor
  · rintro ⟨t,h,g⟩
    rw [unique h f,r] at g
    exact g
  exact fun h => ⟨_,f,r.trans h⟩

theorem modified {x : Row} {j n : Nat} {a : Bits} (h : Ready x j n a) (b : Bool) :
    Ready (replace x (site (j+2*n)-2) b) j n {a with b := b} := by
  constructor
  · intro i l u
    rw [replace,if_neg (by omega),h.gap i l u]
  let r := site (j+2*n)
  have f : read (replace x (r-2) b) r={read x r with b := b} := by
    simp (disch := omega) only [read,replace,if_pos,if_neg,ite_true]
  exact f.trans (by unfold r;rw [h.packet];rfl)

/-- The generated low bit controls both the next borrow and the
possible change of the high bit. The two choices are compared with
all other cells fixed, including the rest of the live tape. -/
theorem control {x : Row} {j n : Nat} {a : Bits} (h : Ready x j (n+1) a) (b : Bool) :
    let y := replace x (site (j+2*(n+1))-2) b
    let z := read (run y 4) (site (j+2*n))
    z.c=(a.c ^^ !b) ∧ z.d=(a.d ^^ (b && a.c)) := by
  dsimp only
  rw [(next (modified h b)).packet]
  exact ⟨rfl,rfl⟩

end Rule30.Grid.Wire.Count
