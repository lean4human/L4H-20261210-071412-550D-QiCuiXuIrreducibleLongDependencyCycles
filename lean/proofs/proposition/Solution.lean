-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.QuadraticForms.QiCuiXuLongCycles

theorem wishpool_solution : wishpool_target_prop := by
  intro k hk
  obtain ⟨m, n, G, hG⟩ :=
    D5.S3.QuadraticForms.QiCuiXuLongCycles.result k hk
  exact ⟨m, n, (G.one, G.two), hG⟩
