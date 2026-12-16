import Rule30.QuickStopCadenceParityEdit
import Rule30.QuickStopTandemAlarm

/-! The first generated 1 reaches the raw head at site 27 on tick 50. A separate single-cell comparison preserves the older suffix and cancels the alarm permanently. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Parity

def comparison (k : Nat) : Window := fun t i => orbit (date k+t) ↑i

theorem noAlarm (t : Nat) : ¬Tandem.alarm orbit t :=
  Tandem.quiet (fun j _ => continuousEdit j)

theorem unchanged (k : Nat) (l : k<4) :
    visible (comparison k) (source true true k)=true := by
  have r : date k≤39 := by unfold date offset;split <;> first | omega | (split <;> omega)
  apply congruent _ (view (show before (start true true) k from
    fun j e => (halt true).1 j (by change j<12;omega)))
  intro t i d _ _
  rw [comparison,orbit,if_pos (by omega)]
  rfl

theorem generated :
    let w := contact true true
    tape (w 0)=[true,true] ∧ append (w 0)=[false,false,true] ∧
    tape (w 1)=[true,false,false,true] ∧ append (w 1)=[false,true] ∧
    tape (w 2)=[false,false,true,false,true] ∧
    tape (w 3)=[false,true,false,true] ∧
    tape (w 4)=[true,false,true] ∧ head (w 4)=true ∧ append (w 4)=[false,true] ∧
    tape (w 5)=[false,true,false,true] := by
  have h (i : Nat) (l : i<12) : before (start true true) (i+1) :=
    fun j e => (halt true).1 j (by change j<12;omega)
  have u (i : Nat) (l : i<12) := (shown (view (show before (start true true) i from
    fun j e => (halt true).1 j (by change j<12;omega)))).2.1
  exact ⟨u 0 (by decide),(selected (h 0 (by decide))).2.1,
    u 1 (by decide),(selected (h 1 (by decide))).2.1,u 2 (by decide),u 3 (by decide),
    u 4 (by decide),(selected (h 4 (by decide))).1,(selected (h 4 (by decide))).2.1,
    u 5 (by decide)⟩

theorem changed :
    date 4=50 ∧ clock (comparison 4)=1 ∧ tape (comparison 4)=[false,false,true] ∧
    head (comparison 4)=false ∧ append (comparison 4)=[] := by
  have v : visible (comparison 4) (cycle 1)=true := by
    apply congruent (v:=fun t i => (push t).testBit (i-1)) _ (by decide +kernel)
    intro t i d l _
    rw [comparison,show date 4=50 by decide,orbit,if_neg (by omega),Nat.add_sub_cancel_left]
    have g := replay t (by omega) (i-1)
    rw [show (1:Int)+↑(i-1:Nat)=↑i by omega] at g
    exact g
  obtain ⟨r,w,f⟩ := shown v
  have h : head (comparison 4)=false := f.resolve_left (running 1).1
  exact ⟨rfl,r,w,h,by rw [append,h];rfl⟩

theorem repeated (n : Nat) :
    visible (comparison (5+n)) (cycle ⟨(5+n)%3,by omega⟩)=true := by
  let p : Phase := ⟨(5+n)%3,by omega⟩
  have w : comparison (5+n)=scan (run (run edited 5) (11*n)) (offset p) := by
    funext t i
    rw [comparison,orbit,if_neg (by unfold date;omega),scan,←run_add,←run_add]
    unfold date p
    congr 2 <;> omega
  rw [w]
  exact recurring (rejoin.returned n) p

theorem preserved :
    tape (comparison 5)=[false,true] ∧
    tape (comparison 5)=(tape (comparison 4)).tail ++ append (comparison 4) := by
  have q : tape (comparison 5)=[false,true] := (shown (repeated 0)).2.1
  exact ⟨q,by rw [q,changed.2.2.1,changed.2.2.2.2];rfl⟩

end Rule30.Quick.Stop.Free.Port.Cadence.Parity
