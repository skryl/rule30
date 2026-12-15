import Rule30.TwoSixValveClock

/-!
Read the current instruction and digit, seek its literal packet,
then hand the actual 77-tick reply row to a continuation. Only
addresses, sizes and the current instruction are retained. The
continuation reads its zero bit at moving coordinate -2. It has
no access to the original board or digit.
-/
namespace Rule30.Two.Six.Valve
open Ray (Label Table)
open Ray.Field (Board Calibrated)
open Log (Entry Loaded)
open Rail.Early (size target)

structure Plan (m : Nat) where
  pc : Label m
  op : Instr (Label m)
  width : Nat
  count : Nat
  elapsed : Nat

variable {m : Nat}

def plan (s : Board) (m : Nat) : Plan m :=
  let a := Log.current s (Ray.ROM.length m) m
  let op := Ray.ROM.decode s.read m a.1
  ⟨a.1,op,a.2.length,Log.limit s (Ray.ROM.length m),
    ticks s (Six.data a.2 0) (Ray.selects op)⟩

def signal (s : Board) (m : Nat) := s.after (plan s m).elapsed

def choose (q : Label m) (op : Instr (Label m)) (b : Bool) : Label m × Mode :=
  match op with
  | .incX j => (j,.twice)
  | .incY j => (j,.triple)
  | .decX j k => if b then (k,.stay) else (j,.half)
  | .decY j k => if b then (k,.stay) else (j,.third)
  | .halt => (q,.stay)

def Plan.pick (c : Plan m) (u : Board) := choose c.pc c.op (u.row (-2))
def Plan.address (c : Plan m) := Log.address (Ray.ROM.length m) c.count

def Plan.mark (c : Plan m) (u : Board) :=
  let q := (c.pick u).1
  continueAt u c.address c.elapsed (target q) (size q)

def Plan.run (c : Plan m) (u : Board) :=
  let r := c.pick u
  let t := continueAt u c.address c.elapsed (Log.target 6) 6
  let b := Log.send t (Ray.ROM.length m) (List.replicate r.1.val 6)
  Log.flow b (Ray.ROM.length m) r.2 0 (c.count-c.width) c.width

def display (s : Board) := (plan s (Log.arity s)).mark (signal s (Log.arity s))
def dispatch (s : Board) := (plan s (Log.arity s)).run (signal s (Log.arity s))

theorem selection (q : Label m) (d : Nat) (op : Instr (Label m)) :
    choose q op (zero d (Ray.selects op))=select q d op := by
  cases op with
  | incX | incY | halt => rfl
  | decX j k =>
    by_cases a : d%2=0 <;> simp [choose,zero,Ray.selects,select,a]
  | decY j k =>
    by_cases a : d%3=0 <;> simp [choose,zero,Ray.selects,select,a]

variable {p : Table m} {a : Entry m} {s : Board}

theorem info (h : Loaded s p a) :
    plan s m=⟨a.1,p a.1,a.2.length,Log.limit s (Ray.ROM.length m),
      ticks s (Six.data a.2 0) (Ray.selects (p a.1))⟩ := by
  simp only [plan,h.data.read,h.table]

theorem reading (h : Loaded s p a) (r : Head s) :
    (signal s m).row (-2)=zero (Six.data a.2 0) (Ray.selects (p a.1)) := by
  rw [signal,info h]
  exact output r (Log.calibration_at h) (h.data.ok.2 0) _

theorem chosen (h : Loaded s p a) (r : Head s) :
    (plan s m).pick (signal s m)=select a.1 (Six.data a.2 0) (p a.1) := by
  rw [Plan.pick,reading h r,info h]
  exact selection _ _ _

theorem fits (h : Loaded s p a) (r : Head s) :
    (plan s m).elapsed<2^(plan s m).address := by
  obtain ⟨w,_,u⟩ := h.data.old
  rw [info h,Plan.address]
  simp only [u.limit]
  exact space h.data.ok r _

theorem end_high (h : Loaded s p a) : s.read (plan s m).address=true := by
  obtain ⟨_,_,g⟩ := h.data.old
  rw [info h,Plan.address]
  simp only [g.limit]
  exact first_one g

theorem continued (h : Loaded s p a) (r : Head s) :
    continueAt (signal s m) (plan s m).address (plan s m).elapsed (Log.target 6) 6=
      Log.write s (Ray.ROM.length m) 6 := by
  have e : s.read (plan s m).address≠Log.target 6 0 := by rw [end_high h];decide
  rw [signal,resume (Log.calibration_at h) (by decide) e (Nat.le_of_lt (fits h r))]
  rfl

theorem display_eq (h : Loaded s p a) (r : Head s) :
    display s=s.after (Rail.Early.announce s) := by
  let q := (Finite.step p a).1
  have e : s.read (plan s m).address≠target q 0 := by
    rw [end_high h];simp [target,Rail.Early.symbol]
  have u : ((plan s m).pick (signal s m)).1=q := congrArg Prod.fst (chosen h r)
  rw [display,h.arity,Plan.mark,u,signal,
    resume (Log.calibration_at h) (by unfold size Rail.Early.slots;omega) e
      (Nat.le_of_lt (fits h r))]
  obtain ⟨w,_,g⟩ := h.data.old
  rw [Rail.Early.local_choice h g,info h,Plan.address]
  simp only [g.limit]
  rfl

theorem first_digit (h : Loaded s p a) :
    Log.cell s (Ray.ROM.length m) (Log.limit s (Ray.ROM.length m)-a.2.length)=
      Six.data a.2 0 := by
  obtain ⟨w,_,g⟩ := h.data.old
  let v := w++Log.labels a.1
  have f : Log.Holds s (Ray.ROM.length m) (v++a.2) := by rw [List.append_assoc];exact g
  have l := h.data.ok.1
  rw [f.limit,List.length_append,Nat.add_sub_cancel,
    f.word _ (by simp only [List.length_append];omega),List.getElem_append_right (Nat.le_refl _),
    Six.data,List.getElem?_eq_getElem l,Option.getD_some]
  simp

theorem dispatch_eq (h : Loaded s p a) (r : Head s) : dispatch s=Log.dispatch s := by
  rw [dispatch,h.arity,Plan.run,continued h r,chosen h r,h.dispatch,Log.pass]
  simp only [info h,h.data.read,first_digit h,Log.labels,List.replicate_succ,Log.send_cons]

end Rule30.Two.Six.Valve
