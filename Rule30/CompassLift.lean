import Rule30.CompassEdge

/-!
Encode the zero flag as a choice between two positive counts.
Both signals have the same phase. An arbitrary number of growth
steps preserves their separation of exactly 202 cells.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Lift
open Ruler

set_option maxRecDepth 18000
set_option maxHeartbeats 16000000

dispatchCutCertificate farZero 52729010246708820941729953239797 3852481295919913980988918038219187033790873 6 11 67874500368965083586 104 71 80 71 0 1 0 60 4100
dispatchCutCertificate farPos 51427146943868323085940295067929129782215791725985667982176838708093452270275295821691966161957275712956765112181386059907068803119269870501755427902032216305942477811795693796199784778229165449901973243469644707709399069943007124267485804757825226855920933934100458198819117710741654638892012014307199269680425572711567361879176218289973701169843708864332937481559436826711645 227684297953006099706599299614174263093680135645989667406521035678033766822846902525244757795871379647418949159330602855216613070044292641698592104917886074184231596503580106396024805035632216546181868571117838737022389450869085423292773672624133426037987689537611422682476415783131878628118698544714245937710456847483484144757668262574603689742612497932763846657043041890372673418344261637997222977180469661397925734800443400007834458735656588579301896620291089638013363657397124092547378368724590032733607623782036248939191931845157925117495425966484128740153 0 1 0 1252 931 80 931 0 1 0 60 6434035414745673674115226520263345083021450110004222339584004

def src (b : Bool) := if b then Form.bare else Form.left
def span (b : Bool) := if b then 197 else 25
def word (b : Bool) := if b then 133213121772755308951179364180347491435937356778726417322453
  else Form.left.word
def width (b : Bool) := if b then 1055 else 79
def time (b : Bool) := if b then 931 else 71
def out (b : Bool) := if b then 18 else 12
def init (b : Bool) := if b then farPos_word else farZero_word
def drive (b : Bool) := if b then farPos_drive else farZero_drive

def patch (j : Int) := stock 0 j ^^ (decide (-16≤j) && (12487:Nat).testBit (16+j).toNat)
def loadRow (x : Row) : Row := fun j => if j<0 then patch j else x j

private theorem route (b : Bool) : Route (src b).group Form.right.group
    (width b+span b) (out b) (init b) (drive b) (time b) := by
  cases b
  · exact farZero
  · exact farPos

private theorem first (b : Bool) (i : Fin (width b)) :
    (init b).testBit i.val=patch (-↑(width b)+i.val) := by
  cases b <;> decide +revert +kernel

private theorem leads (b : Bool) (t : Fin (time b)) (i : Fin 2) :
    (drive b).testBit (2*t.val+i.val)=stock t.val (-↑(width b)+i.val) := by
  cases b <;> decide +revert +kernel

private theorem positions (b : Bool) :
    16<width b ∧ LowEq (init b >>> width b) (word b) (span b) ∧
    5≤out b ∧ LowEq (evolve (init b) (time b)) 17 5 ∧
    Aligned .right (time b) (-↑(width b)) := by
  cases b <;> unfold Aligned <;> decide +kernel

variable {x : Row} {c : Nat} {b : Bool}

theorem Record.entry (h : Compass.Record c x) (e : decide (c≠0)=b) :
    Mark (src b).group (span b) (word b) (loadRow x) 0 := by
  by_cases z : c=0
  · subst c
    have a := (h.copy (x:=loadRow x) (fun _ hi => if_neg (by omega))).2
    rw [←e]
    exact a
  rw [←e,decide_eq_true z]
  have tab : ∀ i : Fin 197, stock 0 i.val=(word true).testBit i.val := by decide +kernel
  refine ⟨fun i hi => ?_,0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩
  change i<197 at hi
  rw [loadRow,if_neg (by omega),h.1 _ (by omega) (by rw [gap,if_neg z];omega),Int.zero_add]
  exact tab ⟨i,hi⟩

theorem install (a : Mark (src b).group (span b) (word b) (loadRow x) 0) :
    Mark (src b).group (width b+span b) (init b) (loadRow x) (-↑(width b)) := by
  refine ⟨fun i hi => ?_,?_⟩
  · by_cases e : i<width b
    · rw [loadRow,if_pos (by omega)]
      exact (first b ⟨i,e⟩).symm
    have h := a.1 (i-width b) (by omega)
    rw [show (0:Int)+↑(i-width b:Nat)= -↑(width b)+i by omega,
      ← (positions b).2.1.read _ (by omega),Nat.testBit_shiftRight,
      show width b+(i-width b)=i by omega] at h
    exact h
  rw [show -↑(width b)+↑(width b+span b:Nat)=(0:Int)+span b by omega]
  exact a.2

theorem launch (a : Mark (src b).group (span b) (word b) (loadRow x) 0) :
    Lane .right (frame (loadRow x) (time b)) (time b) (-↑(width b)) ∧
    Clean (loadRow x) 0 (time b) (-↑(width b)) := by
  obtain ⟨last,trace⟩ := route b _ _ (install a)
  have pos := positions b
  have edge (t : Nat) (lt : t<time b) (i : Nat) (lo : i<2) :
      frame (loadRow x) t (-↑(width b)+i)=stock t (-↑(width b)+i) := by
    rw [trace _ lt _ lo,Nat.testBit_shiftRight]
    exact leads b ⟨t,lt⟩ ⟨i,lo⟩
  have lower (t : Nat) (le : t≤time b) (j : Int) (lo : j< -↑(width b)) :
      frame (loadRow x) t j=stock t j := by
    induction t generalizing j with
    | zero =>
      rw [origin,loadRow,if_pos (by omega),patch,
        decide_eq_false (by omega),Bool.false_and,Bool.xor_false]
    | succ t ih =>
      have prev (k : Int) (hk : k< -↑(width b)+2) :
          frame (loadRow x) t k=stock t k := by
        by_cases low : k< -↑(width b)
        · exact ih (by omega) _ low
        have d := edge t (by omega) (k+width b).toNat (by omega)
        rwa [show -↑(width b)+↑(k+width b).toNat=k by omega] at d
      rw [add,tick,prev _ (by omega),prev _ (by omega),prev _ (by omega),stock.next]
  constructor
  · refine ⟨pos.2.2.2.2,⟨fun i hi => ?_,0,by decide,fun _ lt => False.elim (Nat.not_lt_zero _ lt)⟩,fun j lo => ?_⟩
    · change i<5 at hi
      exact (last.1 _ (Nat.lt_of_lt_of_le hi pos.2.2.1)).trans (pos.2.2.2.1.read _ hi)
    simp [lower _ (Nat.le_refl _) j lo]
  intro t lt j lo
  rw [Nat.zero_add]
  by_cases low : j< -↑(width b)
  · exact lower _ (by omega) j low
  have d := edge t lt (j+width b).toNat (by omega)
  rwa [show -↑(width b)+↑(j+width b).toNat=j by omega] at d

def store (c : Nat) := if c=0 then 2 else 1

theorem raised (h : Compass.Record c x) :
    Lane .right (frame (loadRow x) 931) 931 (gap (store c)-1252) ∧
    Clean (loadRow x) 0 931 (-1252) := by
  by_cases z : c=0
  · subst c
    have e := launch (Record.entry h (b:=false) rfl)
    change Lane .right (frame (loadRow x) 71) 71 (-79) ∧ Clean (loadRow x) 0 71 (-79) at e
    obtain ⟨a,b⟩ := e.1.right 86
    rw [←add] at a
    have u := e.2.join b (by decide)
    exact ⟨a,fun t lt j lo => u t lt j (by omega)⟩
  have e := launch (Record.entry h (b:=true) (decide_eq_true z))
  change Lane .right (frame (loadRow x) 931) 931 (-1055) ∧ Clean (loadRow x) 0 931 (-1055) at e
  rw [store,if_neg z]
  exact ⟨e.1,fun t lt j lo => e.2 t lt j (by omega)⟩

end Rule30.Rotor.Front.Pair.Compass.Port.Lift
