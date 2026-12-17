import Rule30.ClockPipelineChange

/-!
After an isolated intervention the fixed alarm sees the entire
new computation on the remaining program. As in normal execution,
this requires nonnegative counter values on the selected branch.
-/
namespace Rule30.ClockPipeline
open Ruler (frame)
open ClockAlarm (Before seam deadline place wall wall_high install Rings)

theorem replaced {x y : Row} {t n : Nat} {j k : Int}
    (a : Before x j n) (b : Before y j n) (ht : t≤n) (hk : j≤k)
    (e : frame y t=change (frame x t) k) :
    frame (wall y j n) t=change (frame (wall x j n) t) k := by
  funext i
  by_cases l : i<j
  · rw [change,if_neg (by omega)]
    exact coincident b a _ ht i l
  rw [change,Ruler.same (wall_high y j n) t i (by omega),
    Ruler.same (wall_high x j n) t i (by omega),e]
  rfl

theorem physical_change {x y : Row} {t n : Nat} {k : Int}
    (a : Before x (seam 0 n) (deadline n)) (b : Before y (seam 0 n) (deadline n))
    (ht : t≤deadline n) (hk : seam 0 n≤k)
    (e : frame y t=change (frame x t) k) :
    run (install y 0 n) t = change (run (install x 0 n) t) (k+↑t-place 0 n) := by
  have z := replaced a b ht hk e
  funext i
  have f := congrFun z (i+place 0 n-↑t)
  rw [change,frame,frame,Int.sub_add_cancel] at f
  rw [install,change,install,ClockAlarm.translate,ClockAlarm.translate]
  simpa only [show i+place 0 n-↑t=k ↔ i=k+↑t-place 0 n by omega] using f

theorem from_here {x : Row} {t n : Nat} {b : Bool}
    (h : ClockAlarm.Train (frame x n) 0 b) (a : n%12=0) (ht : t≤n) :
    Rings (run (install x 0 n) t) ↔ b=false := by
  constructor
  · rintro ⟨u,e⟩
    rw [←run_add] at e
    exact (ClockAlarm.detects h rfl a).mp ⟨_,e⟩
  intro z
  have hit := ((ClockAlarm.valid_result h rfl a).1 z).1
  refine ⟨deadline n-t,?_⟩
  rw [←run_add,show t+(deadline n-t)=deadline n by unfold deadline;omega]
  exact hit

theorem effect {as bs : Program} {b : Bool} (v : Valid (as++bs) b)
    (alternate : Valid bs (!(output as b))) :
    Rings (change (run (seed (as++bs) b) (duration as)) (site as bs)) ↔
      output bs (!(output as b))=false := by
  let t := duration as
  let n := duration (as++bs)
  let x := prepared (as++bs) b
  have h : t≤n := by unfold t n;rw [time_add];omega
  have activate := (v.boundary (initialized _ _)).1.change
  obtain ⟨y,e⟩ := rewind_exists (finite_change (prepared_right (as++bs) b) t (address bs)) t
  have g : ClockAlarm.Train (frame y n) 0 (output bs (!(output as b))) := by
    rw [show n=t+duration bs from time_add _ _,Ruler.add,e]
    exact (activate.finish alternate).train
  have before := (ClockAlarm.route (terminal v) rfl (aligned _)).1
  have updated := (ClockAlarm.route g rfl (aligned _)).1
  have p := safe bs
  have q := physical_change before updated (t:=t) (k:=address bs)
    (by change t≤deadline n;unfold deadline;omega) (by unfold seam;omega) e
  rw [← from_here g (aligned _) h,q]
  rfl

end Rule30.ClockPipeline
